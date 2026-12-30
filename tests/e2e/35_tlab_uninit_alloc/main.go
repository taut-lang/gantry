package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"runtime"
	"strings"
	"sync"
)

type JsonPayload struct {
	Name   string `json:"name"`
	Count  int    `json:"count"`
	Values []int  `json:"values"`
}

//go:noinline
func poisonMediumBins() uint64 {
	sizes := []int{512, 513, 1024, 1500, 2048, 3072, 4096, 6144, 8192, 12288, 16384, 24576, 32768, 49152, 65536, 65537}
	var sum uint64
	for round := 0; round < 4; round++ {
		for _, sz := range sizes {
			b := make([]byte, sz)
			for i := 0; i < sz; i++ {
				switch i & 3 {
				case 0:
					b[i] = 0xDE
				case 1:
					b[i] = 0xAD
				case 2:
					b[i] = 0xBE
				default:
					b[i] = 0xEF
				}
			}
			sum += uint64(b[0]) + uint64(b[sz-1])
		}
	}
	return sum
}

//go:noinline
func makePattern(n int, seed byte) []byte {
	b := make([]byte, n)
	for i := 0; i < n; i++ {
		b[i] = byte((i*31 + int(seed) + 17) & 0x7F)
		if b[i] < 32 {
			b[i] += 32
		}
	}
	return b
}

//go:noinline
func checkUninitPaths(sz int, seed byte) uint64 {
	src := makePattern(sz, seed)
	// 1. string([]byte) -> gantry_rt_bytes_to_string (escaping via return/comparison)
	s := string(src)
	if len(s) != sz {
		panic("bytes_to_string len mismatch")
	}
	for i := 0; i < sz; i++ {
		if s[i] != src[i] {
			panic("bytes_to_string byte mismatch")
		}
	}

	// 2. []byte(string) -> gantry_rt_string_to_bytes
	rt := []byte(s)
	if len(rt) != sz || cap(rt) != sz {
		panic("string_to_bytes len/cap mismatch")
	}
	for i := 0; i < sz; i++ {
		if rt[i] != src[i] {
			panic("string_to_bytes byte mismatch")
		}
	}

	// 3. make([]byte, len(src)) + copy(dst, src) -> upgrade_make_copy_to_uninit
	cp := make([]byte, len(src))
	if copy(cp, src) != sz {
		panic("make+copy count mismatch")
	}
	for i := 0; i < sz; i++ {
		if cp[i] != src[i] {
			panic("make+copy byte mismatch")
		}
	}

	// 4. Pairwise s1 + s2 and k-way s1 + s2 + s3 + s4 -> gantry_rt_gc_str_concat_n
	q := sz / 4
	p1 := s[:q]
	p2 := s[q : 2*q]
	p3 := s[2*q : 3*q]
	p4 := s[3*q:]
	pair := p1 + p2
	if len(pair) != 2*q || pair != s[:2*q] {
		panic("pairwise concat mismatch")
	}
	kway := p1 + p2 + p3 + p4
	if len(kway) != sz || kway != s {
		panic("k-way concat mismatch")
	}

	// 5. strings.Builder & bytes.Buffer growing across medium bins
	var sb strings.Builder
	sb.WriteString(p1)
	sb.WriteString(p2)
	sb.WriteString(p3)
	sb.WriteString(p4)
	if sb.String() != s {
		panic("strings.Builder mismatch")
	}

	var bb bytes.Buffer
	bb.Write(src[:q])
	bb.Write(src[q : 2*q])
	bb.Write(src[2*q : 3*q])
	bb.Write(src[3*q:])
	if !bytes.Equal(bb.Bytes(), src) {
		panic("bytes.Buffer mismatch")
	}

	// 6. append(dst, src...) + spare-tail zeroing check (`dst[:cap(dst)]`)
	var grown []byte
	grown = append(grown, src[:q]...)
	grown = append(grown, src[q:]...)
	if len(grown) != sz {
		panic("append spread len mismatch")
	}
	for i := 0; i < sz; i++ {
		if grown[i] != src[i] {
			panic("append spread content mismatch")
		}
	}
	full := grown[:cap(grown)]
	for i := sz; i < len(full); i++ {
		if full[i] != 0 {
			panic("append spread leaked non-zero poison into spare capacity")
		}
	}

	// 7. Dense scalar noscan slice literal
	lit := []uint64{uint64(sz), uint64(seed), uint64(s[0]), uint64(s[sz-1]), 0x1122334455667788}
	var h uint64 = 1469598103934665603
	for i := 0; i < sz; i += 17 {
		h ^= uint64(kway[i])
		h *= 1099511628211
	}
	for _, v := range lit {
		h ^= v
		h *= 1099511628211
	}
	return h
}

//go:noinline
func checkPointerSlicesZeroedAfterPoison() int64 {
	// Poison all medium bins, recycle via GC, then allocate pointer-bearing slices!
	_ = poisonMediumBins()
	runtime.GC()

	counts := []int{256, 512, 1024, 2048}
	var total int64
	for _, n := range counts {
		ptrs := make([]*int, n)
		// Every pointer slot MUST be strictly nil (never stale 0xDEADBEEF)!
		for i, p := range ptrs {
			if p != nil {
				panic("pointer-bearing slice contained stale non-nil garbage!")
			}
			_ = i
		}
		// Trigger GC while slice holds all nils (proves zero false GC pointer deref!)
		runtime.GC()

		// Populate real heap pointers and verify GC preserves every live target
		for i := 0; i < n; i += 16 {
			v := i*3 + n
			ptrs[i] = &v
		}
		runtime.GC()
		for i := 0; i < n; i += 16 {
			if ptrs[i] == nil || *ptrs[i] != i*3+n {
				panic("live pointer slice element corrupted across GC!")
			}
			total += int64(*ptrs[i])
		}
	}
	return total
}

//go:noinline
func checkJsonMarshalNoPoisonTail() int {
	_ = poisonMediumBins()
	runtime.GC()
	vals := make([]int, 160)
	for i := range vals {
		vals[i] = i*7 + 1
	}
	payload := JsonPayload{
		Name:   "gantry-tier3-tlab-uninit",
		Count:  len(vals),
		Values: vals,
	}
	raw, err := json.Marshal(payload)
	if err != nil {
		panic(err.Error())
	}
	// Verify reslicing to cap(raw) sees ZERO stale 0xDEADBEEF bytes!
	full := raw[:cap(raw)]
	for i := len(raw); i < len(full); i++ {
		if full[i] != 0 {
			panic("json.Marshal exposed non-zero stale tail bytes via raw[:cap(raw)]!")
		}
	}
	var back JsonPayload
	if err := json.Unmarshal(raw, &back); err != nil {
		panic(err.Error())
	}
	if back.Name != payload.Name || back.Count != payload.Count || len(back.Values) != len(payload.Values) {
		panic("json roundtrip mismatch")
	}
	return len(raw)
}

//go:noinline
func checkMultiGoroutineMediumChurn() uint64 {
	const workers = 6
	const iters = 24
	results := make([]uint64, workers)
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func(id int) {
			defer wg.Done()
			var acc uint64
			sizes := []int{600, 1500, 3500, 7500, 15000, 30000, 60000}
			for it := 0; it < iters; it++ {
				sz := sizes[(id+it)%len(sizes)]
				// Poison, churn, and verify uninit + pointer allocations concurrently
				p := make([]byte, sz)
				for i := 0; i < sz; i += 64 {
					p[i] = 0xDE
				}
				acc ^= checkUninitPaths(sz, byte(id*13+it))
				if it%8 == 0 {
					ptrs := make([]*int, 256)
					for _, q := range ptrs {
						if q != nil {
							panic("MT pointer slice non-nil!")
						}
					}
					v := id*1000 + it
					ptrs[id] = &v
					acc ^= uint64(*ptrs[id])
				}
				if it%12 == 0 {
					runtime.GC()
				}
			}
			results[id] = acc
		}(w)
	}
	wg.Wait()
	// Collect after worker threads retire to verify thread-exit cache drain
	runtime.GC()
	var total uint64
	for _, r := range results {
		total ^= r
	}
	return total
}

func main() {
	// 1. Adversarial poison + GC + uninit checks across all 7 medium bins + boundaries
	pSum := poisonMediumBins()
	runtime.GC()
	testSizes := []int{512, 513, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 65537}
	var uninitHash uint64
	for idx, sz := range testSizes {
		uninitHash ^= checkUninitPaths(sz, byte(idx+1))
	}
	// Repeat after a second GC cycle to exercise warm cache hits
	runtime.GC()
	for idx, sz := range testSizes {
		uninitHash ^= checkUninitPaths(sz, byte(idx+51))
	}

	// 2. Pointer-bearing negative control after 0xDEADBEEF poison
	ptrSum := checkPointerSlicesZeroedAfterPoison()

	// 3. json.Marshal tail-safety check after 0xDEADBEEF poison
	jsonLen := checkJsonMarshalNoPoisonTail()

	// 4. Multi-goroutine stress + thread-exit drain + STW GC
	mtHash := checkMultiGoroutineMediumChurn()

	fmt.Printf("poison=%d uninit=%d ptr=%d json=%d mt=%d ok=true\n", pSum, uninitHash, ptrSum, jsonLen, mtHash)
}
