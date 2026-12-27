package main

import (
	"encoding/binary"
	"fmt"
	"math"
	"sort"
)

// Sweet-class `bleve-index` full-text inverted index, tokenization, varint-compressed
// posting lists, and BM25 multi-term query ranking macro-benchmark.

type posting struct {
	docID int
	freq  int
}

type encodedPostings struct {
	docFreq int
	data    []byte
}

var stopWords = map[string]struct{}{
	"the": {}, "and": {}, "for": {}, "with": {}, "that": {}, "this": {},
	"from": {}, "into": {}, "over": {}, "when": {}, "then": {}, "than": {},
}

func stemASCII(w string) string {
	n := len(w)
	if n > 5 && w[n-3:] == "ing" {
		return w[:n-3]
	}
	if n > 4 && w[n-2:] == "ed" {
		return w[:n-2]
	}
	if n > 4 && w[n-2:] == "er" {
		return w[:n-2]
	}
	if n > 3 && w[n-1] == 's' && w[n-2] != 's' {
		return w[:n-1]
	}
	return w
}

func tokenizeInto(text string, buf []byte, out []string) []string {
	out = out[:0]
	n := len(text)
	i := 0
	for i < n {
		for i < n {
			c := text[i]
			if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') {
				break
			}
			i++
		}
		if i >= n {
			break
		}
		buf = buf[:0]
		for i < n {
			c := text[i]
			if c >= 'A' && c <= 'Z' {
				buf = append(buf, c+('a'-'A'))
				i++
			} else if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') {
				buf = append(buf, c)
				i++
			} else {
				break
			}
		}
		if len(buf) < 3 {
			continue
		}
		tok := stemASCII(string(buf))
		if _, isStop := stopWords[tok]; isStop {
			continue
		}
		out = append(out, tok)
	}
	return out
}

func encodePostings(ps []posting) encodedPostings {
	var scratch [binary.MaxVarintLen64]byte
	buf := make([]byte, 0, len(ps)*3)
	prevDoc := 0
	for _, p := range ps {
		delta := uint64(p.docID - prevDoc)
		prevDoc = p.docID
		k := binary.PutUvarint(scratch[:], delta)
		buf = append(buf, scratch[:k]...)
		k = binary.PutUvarint(scratch[:], uint64(p.freq))
		buf = append(buf, scratch[:k]...)
	}
	return encodedPostings{docFreq: len(ps), data: buf}
}

func decodePostings(ep encodedPostings, out []posting) []posting {
	out = out[:0]
	b := ep.data
	docID := 0
	for len(b) > 0 {
		delta, n1 := binary.Uvarint(b)
		if n1 <= 0 {
			break
		}
		b = b[n1:]
		freq, n2 := binary.Uvarint(b)
		if n2 <= 0 {
			break
		}
		b = b[n2:]
		docID += int(delta)
		out = append(out, posting{docID: docID, freq: int(freq)})
	}
	return out
}

type scoredDoc struct {
	docID int
	score float64
}

func main() {
	vocab := []string{
		"Compiler", "Verification", "Kernel", "Memory", "Vector", "Pipeline",
		"Runtime", "Garbage", "Collector", "Scheduler", "Channel", "Goroutine",
		"Bytecode", "Register", "Allocation", "Bounds", "Checking", "Elimination",
		"Inlining", "Devirtualization", "Escape", "Analysis", "Lowering", "Backend",
		"Network", "Socket", "Router", "Protocol", "Parsing", "Streaming",
		"Compression", "Index", "Posting", "Ranking", "Query", "Scoring",
		"Distributed", "Consensus", "Snapshot", "Storage", "Indexers", "Searching",
		"Optimizing", "Scheduling", "Allocating", "Streaming", "Checking", "Compiling",
		"the", "and", "for", "with", "from", "into", "over", "this",
	}

	const numDocs = 2400
	const wordsPerDoc = 42

	var rng uint64 = 0x517cc1b727220a95
	nextRand := func() uint64 {
		rng ^= rng << 13
		rng ^= rng >> 7
		rng ^= rng << 17
		return rng
	}

	rawIndex := make(map[string][]posting, 256)
	docLens := make([]int, numDocs)
	totalLen := 0

	tokBuf := make([]byte, 0, 64)
	toks := make([]string, 0, 64)
	docScratch := make([]byte, 0, 512)

	for docID := 0; docID < numDocs; docID++ {
		docScratch = docScratch[:0]
		topicBase := int(nextRand() % uint64(len(vocab)-12))
		for w := 0; w < wordsPerDoc; w++ {
			if w > 0 {
				if (w & 7) == 0 {
					docScratch = append(docScratch, ',', ' ')
				} else {
					docScratch = append(docScratch, ' ')
				}
			}
			var idx int
			if (nextRand() & 3) == 0 {
				idx = topicBase + int(nextRand()%12)
			} else {
				idx = int(nextRand() % uint64(len(vocab)))
			}
			docScratch = append(docScratch, vocab[idx]...)
		}
		toks = tokenizeInto(string(docScratch), tokBuf, toks)
		docLens[docID] = len(toks)
		totalLen += len(toks)

		tf := make(map[string]int, len(toks))
		for _, t := range toks {
			tf[t]++
		}
		for term, freq := range tf {
			rawIndex[term] = append(rawIndex[term], posting{docID: docID, freq: freq})
		}
	}

	terms := make([]string, 0, len(rawIndex))
	for k := range rawIndex {
		terms = append(terms, k)
	}
	sort.Strings(terms)

	compIndex := make(map[string]encodedPostings, len(terms))
	totalCompressedBytes := 0
	for _, t := range terms {
		ep := encodePostings(rawIndex[t])
		compIndex[t] = ep
		totalCompressedBytes += len(ep.data)
	}

	avgDocLen := float64(totalLen) / float64(numDocs)
	const k1 = 1.2
	const bParam = 0.75

	// Run 120 multi-term BM25 queries
	var checksum uint64 = uint64(totalCompressedBytes) ^ 14695981039346656037
	decoded := make([]posting, 0, numDocs)
	scores := make([]float64, numDocs)
	touched := make([]int, 0, numDocs)
	ranked := make([]scoredDoc, 0, numDocs)

	for q := 0; q < 120; q++ {
		touched = touched[:0]
		for ti := 0; ti < 3; ti++ {
			term := terms[(q*7+ti*13)%len(terms)]
			ep := compIndex[term]
			idf := math.Log(1.0 + (float64(numDocs-ep.docFreq)+0.5)/(float64(ep.docFreq)+0.5))
			decoded = decodePostings(ep, decoded)
			for _, p := range decoded {
				if scores[p.docID] == 0 {
					touched = append(touched, p.docID)
				}
				tf := float64(p.freq)
				denom := tf + k1*(1.0-bParam+bParam*(float64(docLens[p.docID])/avgDocLen))
				scores[p.docID] += idf * ((tf * (k1 + 1.0)) / denom)
			}
		}
		ranked = ranked[:0]
		for _, id := range touched {
			ranked = append(ranked, scoredDoc{docID: id, score: scores[id]})
			scores[id] = 0
		}
		sort.Slice(ranked, func(i, j int) bool {
			if ranked[i].score != ranked[j].score {
				return ranked[i].score > ranked[j].score
			}
			return ranked[i].docID < ranked[j].docID
		})
		topN := 10
		if len(ranked) < topN {
			topN = len(ranked)
		}
		for i := 0; i < topN; i++ {
			qScoreInt := uint64(math.Round(ranked[i].score * 10000.0))
			checksum ^= uint64(ranked[i].docID+1)*37 + qScoreInt
			checksum *= 1099511628211
		}
	}

	fmt.Println(checksum)
}
