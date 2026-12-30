package main

import (
	"fmt"
	"reflect"
	"runtime"
	"sync"
	"unicode/utf8"
)

type Point struct {
	X int64
	Y int64
}

//go:noinline
func clobberStack(depth int) int64 {
	var buf [32]int64
	for i := range buf {
		buf[i] = int64(depth*100 + i + 7)
	}
	if depth <= 0 {
		return buf[0] + buf[31]
	}
	return buf[depth&31] + clobberStack(depth-1)
}

//go:noinline
func nonEscapingDirectMapLookup(m map[string]int, n int) int {
	var buf [16]byte
	buf[0] = 'k'
	buf[1] = 'e'
	buf[2] = 'y'
	buf[3] = '_'
	acc := 0
	for i := 0; i < n; i++ {
		buf[4] = byte('0' + (i % 10))
		buf[5] = byte('a' + ((i / 10) % 26))
		acc += m[string(buf[:6])]
	}
	return acc
}

//go:noinline
func nonEscapingStringKeyLookup(m map[string]int, n int) int {
	var buf [16]byte
	buf[0] = 'k'
	buf[1] = 'e'
	buf[2] = 'y'
	buf[3] = '_'
	acc := 0
	for i := 0; i < n; i++ {
		buf[4] = byte('0' + (i % 10))
		buf[5] = byte('a' + ((i / 10) % 26))
		k := string(buf[:6])
		if v, ok := m[k]; ok {
			acc += v
		}
		if k == "key_3b" {
			acc += 7
		}
		if k < "key_5a" {
			acc++
		}
	}
	return acc
}

//go:noinline
func nonEscapingCopyAndUtf8(n int) int {
	var src [12]byte
	var dst [12]byte
	src[0] = 0xE2
	src[1] = 0x82
	src[2] = 0xAC // U+20AC Euro sign (3 bytes)
	src[3] = 'A'
	acc := 0
	for i := 0; i < n; i++ {
		src[3] = byte('A' + (i % 26))
		copied := copy(dst[:], src[:4])
		r1, w1 := utf8.DecodeRune(dst[:copied])
		r2, w2 := utf8.DecodeRune(dst[w1:copied])
		acc += int(r1) + w1 + int(r2) + w2
	}
	return acc
}

//go:noinline
func nonEscapingDeepEqual(n int) int {
	acc := 0
	for i := 0; i < n; i++ {
		a := Point{X: int64(i), Y: int64(i * 3)}
		b := Point{X: int64(i), Y: int64(i * 3)}
		if reflect.DeepEqual(a, b) {
			acc++
		}
	}
	return acc
}

// Negative control 1: returning a slice grown in-place (`slice_grow` ret_alias!) MUST stay heap-valid!
//go:noinline
func escapingSliceRetAlias(seed int64) []int64 {
	s := make([]int64, 0, 8)
	s = append(s, seed+1, seed+2, seed+3, seed+4)
	return s
}

// Negative control 2: returning a small map (`map_init_stack` ret_alias!) MUST stay heap-valid!
//go:noinline
func escapingMapRetAlias(seed int) map[int]int {
	m := make(map[int]int)
	m[1] = seed + 10
	m[2] = seed + 20
	return m
}

// Negative control 3: copying a pointer-holding struct via `copy` into an escaping destination MUST keep inner ptr valid!
//go:noinline
func escapingContainerCopy(dst []*Point, seed int64) {
	p := &Point{X: seed, Y: seed * 2}
	src := []*Point{p}
	copy(dst, src)
}

// Negative control 4: sending a pointer-holding struct over a channel (`chan_send`) MUST keep inner ptr valid!
//go:noinline
func escapingChanSendPtr(ch chan *Point, seed int64) {
	p := &Point{X: seed + 100, Y: seed + 200}
	ch <- p
}

// Negative control 5: `sync.Map.Load` with uncomparable slice key MUST unwind cleanly via DWARF-EH to `recover()`!
//go:noinline
func syncMapUncomparableRecovers() (recovered bool) {
	defer func() {
		if r := recover(); r != nil {
			recovered = true
		}
	}()
	var sm sync.Map
	sm.Store("ok", 1)
	_, _ = sm.Load([]int{1, 2, 3})
	return false
}

func main() {
	m := make(map[string]int)
	for i := 0; i < 260; i++ {
		k := fmt.Sprintf("key_%d%c", i%10, byte('a'+(i/10)%26))
		m[k] = i + 1
	}

	// Warm up then run positive non-escaping workloads
	_ = nonEscapingDirectMapLookup(m, 10)
	_ = nonEscapingStringKeyLookup(m, 10)
	_ = nonEscapingCopyAndUtf8(10)
	_ = nonEscapingDeepEqual(10)

	var msBefore, msAfter runtime.MemStats
	runtime.ReadMemStats(&msBefore)
	rCopy := nonEscapingCopyAndUtf8(1000)
	runtime.ReadMemStats(&msAfter)
	copyAllocs := msAfter.Mallocs - msBefore.Mallocs

	runtime.ReadMemStats(&msBefore)
	rMapDirect := nonEscapingDirectMapLookup(m, 1000)
	runtime.ReadMemStats(&msAfter)
	mapDirectAllocs := msAfter.Mallocs - msBefore.Mallocs

	rMap := nonEscapingStringKeyLookup(m, 1000)
	rEq := nonEscapingDeepEqual(200)

	// Negative controls with aggressive stack clobbering between return and read!
	sl := escapingSliceRetAlias(40)
	_ = clobberStack(48)
	if len(sl) != 4 || sl[0] != 41 || sl[3] != 44 {
		panic("escapingSliceRetAlias corrupted")
	}

	mp := escapingMapRetAlias(7)
	_ = clobberStack(48)
	if mp[1] != 17 || mp[2] != 27 {
		panic("escapingMapRetAlias corrupted")
	}

	dst := make([]*Point, 1)
	escapingContainerCopy(dst, 99)
	_ = clobberStack(48)
	if dst[0] == nil || dst[0].X != 99 || dst[0].Y != 198 {
		panic("escapingContainerCopy corrupted")
	}

	ch := make(chan *Point, 1)
	escapingChanSendPtr(ch, 55)
	_ = clobberStack(48)
	gotP := <-ch
	if gotP == nil || gotP.X != 155 || gotP.Y != 255 {
		panic("escapingChanSendPtr corrupted")
	}

	rec := syncMapUncomparableRecovers()
	if !rec {
		panic("syncMapUncomparableRecovers failed to catch panic")
	}

	fmt.Printf("map=%d mapDir=%d copy=%d eq=%d sl=%d mp=%d dst=%d ch=%d rec=%v copyAllocsZero=%v mapAllocsZero=%v\n",
		rMap, rMapDirect, rCopy, rEq, sl[0]+sl[3], mp[1]+mp[2], dst[0].X+dst[0].Y, gotP.X+gotP.Y, rec, copyAllocs == 0, mapDirectAllocs == 0)
}
