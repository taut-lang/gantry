package main

import (
	"fmt"
	"sort"
)

// Sweet-class `biogo-igor` genomic interval-tree & overlap clustering macro-benchmark.
// Exercises augmented pointer-rich binary search trees (`maxEnd` pruning), GC allocation
// & traversal, slice sorting, and bioinformatics read-pile clustering.

type genInterval struct {
	id     int
	chrom  int
	start  int
	end    int
	score  int
	strand byte
}

type ivNode struct {
	iv     genInterval
	maxEnd int
	height int
	left   *ivNode
	right  *ivNode
}

func nodeHeight(n *ivNode) int {
	if n == nil {
		return 0
	}
	return n.height
}

func nodeMaxEnd(n *ivNode) int {
	if n == nil {
		return -1
	}
	return n.maxEnd
}

func updateNode(n *ivNode) {
	lh := nodeHeight(n.left)
	rh := nodeHeight(n.right)
	if lh > rh {
		n.height = lh + 1
	} else {
		n.height = rh + 1
	}
	me := n.iv.end
	if lm := nodeMaxEnd(n.left); lm > me {
		me = lm
	}
	if rm := nodeMaxEnd(n.right); rm > me {
		me = rm
	}
	n.maxEnd = me
}

func rotateRight(y *ivNode) *ivNode {
	x := y.left
	t2 := x.right
	x.right = y
	y.left = t2
	updateNode(y)
	updateNode(x)
	return x
}

func rotateLeft(x *ivNode) *ivNode {
	y := x.right
	t2 := y.left
	y.left = x
	x.right = t2
	updateNode(x)
	updateNode(y)
	return y
}

func insertInterval(n *ivNode, iv genInterval) *ivNode {
	if n == nil {
		return &ivNode{iv: iv, maxEnd: iv.end, height: 1}
	}
	if iv.start < n.iv.start || (iv.start == n.iv.start && iv.end < n.iv.end) {
		n.left = insertInterval(n.left, iv)
	} else {
		n.right = insertInterval(n.right, iv)
	}
	updateNode(n)
	bal := nodeHeight(n.left) - nodeHeight(n.right)
	if bal > 1 {
		if iv.start > n.left.iv.start || (iv.start == n.left.iv.start && iv.end >= n.left.iv.end) {
			n.left = rotateLeft(n.left)
		}
		return rotateRight(n)
	}
	if bal < -1 {
		if iv.start < n.right.iv.start || (iv.start == n.right.iv.start && iv.end < n.right.iv.end) {
			n.right = rotateRight(n.right)
		}
		return rotateLeft(n)
	}
	return n
}

func queryOverlaps(n *ivNode, qStart, qEnd int, out *[]genInterval) {
	if n == nil || n.maxEnd <= qStart {
		return
	}
	if n.left != nil && n.left.maxEnd > qStart {
		queryOverlaps(n.left, qStart, qEnd, out)
	}
	if n.iv.start < qEnd && n.iv.end > qStart {
		*out = append(*out, n.iv)
	}
	if n.iv.start < qEnd && n.right != nil {
		queryOverlaps(n.right, qStart, qEnd, out)
	}
}

type cluster struct {
	chrom      int
	start      int
	end        int
	readCount  int
	totalScore int
}

func buildClusters(reads []genInterval, gap int) []cluster {
	sort.Slice(reads, func(i, j int) bool {
		if reads[i].chrom != reads[j].chrom {
			return reads[i].chrom < reads[j].chrom
		}
		if reads[i].start != reads[j].start {
			return reads[i].start < reads[j].start
		}
		return reads[i].end < reads[j].end
	})
	clusters := make([]cluster, 0, len(reads)/4+1)
	for _, r := range reads {
		if len(clusters) == 0 {
			clusters = append(clusters, cluster{
				chrom:      r.chrom,
				start:      r.start,
				end:        r.end,
				readCount:  1,
				totalScore: r.score,
			})
			continue
		}
		last := &clusters[len(clusters)-1]
		if last.chrom == r.chrom && r.start <= last.end+gap {
			if r.end > last.end {
				last.end = r.end
			}
			last.readCount++
			last.totalScore += r.score
		} else {
			clusters = append(clusters, cluster{
				chrom:      r.chrom,
				start:      r.start,
				end:        r.end,
				readCount:  1,
				totalScore: r.score,
			})
		}
	}
	return clusters
}

func main() {
	const numChroms = 4
	const numReads = 36000
	const numQueries = 12000

	var rng uint64 = 0x9e3779b97f4a7c15
	nextRand := func() uint64 {
		rng ^= rng << 13
		rng ^= rng >> 7
		rng ^= rng << 17
		return rng
	}

	trees := make([]*ivNode, numChroms)
	reads := make([]genInterval, 0, numReads)

	for i := 0; i < numReads; i++ {
		chrom := int(nextRand() % numChroms)
		hotspot := int((nextRand() % 400) * 1000)
		offset := int(nextRand() % 750)
		length := 60 + int(nextRand()%240)
		start := hotspot + offset
		end := start + length
		score := int(10 + (nextRand() % 90))
		strand := byte('+')
		if (nextRand() & 1) != 0 {
			strand = '-'
		}
		iv := genInterval{
			id:     i,
			chrom:  chrom,
			start:  start,
			end:    end,
			score:  score,
			strand: strand,
		}
		reads = append(reads, iv)
		trees[chrom] = insertInterval(trees[chrom], iv)
	}

	var checksum uint64 = 14695981039346656037
	hits := make([]genInterval, 0, 64)
	for q := 0; q < numQueries; q++ {
		chrom := int(nextRand() % numChroms)
		hotspot := int((nextRand() % 400) * 1000)
		qStart := hotspot + int(nextRand()%600)
		qEnd := qStart + 150 + int(nextRand()%350)
		hits = hits[:0]
		queryOverlaps(trees[chrom], qStart, qEnd, &hits)
		var qScore uint64
		for i := 0; i < len(hits); i++ {
			qScore += uint64(hits[i].score) + uint64(hits[i].end-hits[i].start)
			if hits[i].strand == '-' {
				qScore ^= uint64(hits[i].id)
			}
		}
		checksum ^= uint64(len(hits))*1315423911 + qScore
		checksum *= 1099511628211
	}

	clusters := buildClusters(reads, 25)
	for i := 0; i < len(clusters); i++ {
		c := clusters[i]
		checksum ^= uint64(c.chrom+1)*7 + uint64(c.end-c.start)*17 + uint64(c.readCount)*31 + uint64(c.totalScore)
		checksum *= 1099511628211
	}

	fmt.Println(checksum)
}
