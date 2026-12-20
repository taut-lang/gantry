package main

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"testing"
	"testing/synctest"
	"time"
)

// Item 19 & R2-A19: Multi-result global var + inferred generic multi-result global surviving GC
func makeGlobalPair() (int, []int) {
	s := make([]int, 4)
	s[0], s[1], s[2], s[3] = 11, 22, 33, 44
	return 7, s
}

func makeGenPair[T any](x T) (T, []T) {
	return x, []T{x, x}
}

var gPairA, gPairB = makeGlobalPair()
var gGenA, gGenB = makeGenPair(42)

// Item 22 & R2-A22: Named map literal + elided struct literal with field sharing global var name
type NamedMap map[int]int

func initKey() int { return 7 }

var gNamedMap = NamedMap{gMapKey: 99}
var gMapKey = initKey()

type ElidedStruct struct{ Field int }

var gElidedSlice = []ElidedStruct{{Field: 123}}
var Field = 999

// Item 20 & R2-A20/21: Nil receiver on `go p.M()`, `go s.M()` via nil embedded `*ValRecv`,
// and nil embedded `*GenInner[T]` method value + sibling-nil safety
type ValRecv struct{ V int }

func (v ValRecv) M() { _ = v.V }

type EmbedPtrWrap struct{ *ValRecv }

type EmbeddedIface interface{ Do() }
type Holder struct{ EmbeddedIface }

// Item 21: Promoted generic value-receiver method value copies embedded value at capture time
type GenInner[T any] struct{ Val T }

func (g GenInner[T]) Get() T { return g.Val }

type GenOuter[T any] struct{ GenInner[T] }
type GenPtrOuter[T any] struct{ *GenInner[T] }
type GenSiblingOuter[T any] struct {
	*ValRecv
	*GenInner[T]
}

// Item 16: Post-increment IV reload MUST still trigger bounds panic at `i == len(s)`
func postIncSlicePanic(s []byte) (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	if len(s) < 4 {
		return false
	}
	var acc byte
	for i := 0; i < 4; {
		i++
		acc += s[i]
	}
	_ = acc
	return false
}

// Item 17: 40-step 64-bit arithmetic chain MUST preserve upper 32 bits
//go:noinline
func chain64(x uint64) uint64 {
	const step = uint64(0x100000001)
	x += step; x += step; x += step; x += step; x += step
	x += step; x += step; x += step; x += step; x += step
	x += step; x += step; x += step; x += step; x += step
	x += step; x += step; x += step; x += step; x += step
	x += step; x += step; x += step; x += step; x += step
	x += step; x += step; x += step; x += step; x += step
	x += step; x += step; x += step; x += step; x += step
	x += step; x += step; x += step; x += step; x += step
	return x
}

// Item 18: `append(f())` single evaluation + aggregate aliasing in `append(s, a, b)`
var appendEvalCount int

func mkAppendSlice() []int {
	appendEvalCount++
	return []int{10, 20}
}

func mkAppendLen() int { return 3 }

type Pair struct{ A, B int }

func must(cond bool, msg string) {
	if !cond {
		panic("FAIL: " + msg)
	}
}

func main() {
	// 1. Item 19 & R2-A19: Multi-result global & inferred generic multi-result global GC survival
	runtime.GC()
	runtime.GC()
	must(gPairA == 7 && len(gPairB) == 4 && gPairB[3] == 44, "item19 multi-result global GC")
	must(gGenA == 42 && len(gGenB) == 2 && gGenB[1] == 42, "r2-a19 generic multi-result global GC")

	// 2. Item 22 & R2-A22: Named map literal init order + elided struct literal
	must(gMapKey == 7 && gNamedMap[7] == 99 && gNamedMap[0] == 0, "item22 named map init order")
	must(len(gElidedSlice) == 1 && gElidedSlice[0].Field == 123 && Field == 999, "r2-a22 elided struct literal")

	// 3. Item 16: Post-increment BCE panic
	must(postIncSlicePanic([]byte{1, 2, 3, 4}), "item16 post-increment slice bounds panic")

	// 4. Item 17: 40-step 64-bit chain upper bits
	got64 := chain64(0)
	want64 := uint64(40) * uint64(0x100000001)
	must(got64 == want64, fmt.Sprintf("item17 64-bit chain got=%x want=%x", got64, want64))

	// 5. Item 18 & R2-A18: `append(f())` single-eval, `append(make([]int, n()))`, & aggregate aliasing
	s1 := append(mkAppendSlice())
	must(appendEvalCount == 1 && len(s1) == 2 && s1[1] == 20, "item18 append(f()) single eval")
	s2 := append(make([]int, mkAppendLen()))
	s2[2] = 77
	must(len(s2) == 3 && s2[2] == 77, "r2-a18 append(make([]int, n()))")
	ps := make([]Pair, 2, 4)
	ps[0] = Pair{1, 2}
	ps[1] = Pair{3, 4}
	ps = append(ps[:1], ps[1], ps[0])
	must(len(ps) == 3 && ps[0] == (Pair{1, 2}) && ps[1] == (Pair{3, 4}) && ps[2] == (Pair{1, 2}), "item18 append aggregate alias")

	// 6. Item 20a & R2-A20: `go p.M()` AND `go s.M()` (nil embedded `*ValRecv`) synchronous panic
	goNilPanicked := false
	func() {
		defer func() {
			if recover() != nil {
				goNilPanicked = true
			}
		}()
		var p *ValRecv
		go p.M()
	}()
	must(goNilPanicked, "item20a go (*T)(nil).ValMethod synchronous panic")
	goEmbNilPanicked := false
	func() {
		defer func() {
			if recover() != nil {
				goEmbNilPanicked = true
			}
		}()
		var w EmbedPtrWrap
		go w.M()
	}()
	must(goEmbNilPanicked, "r2-a20 go EmbedPtrWrap{nil}.M() synchronous panic")

	// 7. Item 20b: `defer h.Do()` promoted nil embedded interface panics
	deferIfacePanicked := false
	func() {
		defer func() {
			if recover() != nil {
				deferIfacePanicked = true
			}
		}()
		var h Holder
		defer h.Do()
	}()
	must(deferIfacePanicked, "item20b defer promoted nil embedded interface panic")

	// 8. Item 21 & R2-A21: Promoted generic value-receiver method value copy + nil embedded ptr panic + sibling-nil ok
	outer := GenOuter[int]{GenInner: GenInner[int]{Val: 123}}
	fn := outer.Get
	outer.Val = 999
	must(fn() == 123, "item21 promoted generic value-receiver method value copy")
	genEmbNilPanicked := false
	func() {
		defer func() {
			if recover() != nil {
				genEmbNilPanicked = true
			}
		}()
		var gp GenPtrOuter[int]
		_ = gp.Get
	}()
	must(genEmbNilPanicked, "r2-a21 nil embedded generic ptr method value panic")
	sib := GenSiblingOuter[int]{ValRecv: nil, GenInner: &GenInner[int]{Val: 55}}
	sibFn := sib.Get
	must(sibFn() == 55, "r2-a21 sibling nil embedded ptr must not panic")

	// 9. Item 2, R2-B2 & Item 8: `os.RemoveAll(".")` rejected, POSIX `foo\.` allowed, `os.CopyFS` O_EXCL
	must(os.RemoveAll(".") != nil, "item2 os.RemoveAll('.') must fail")
	tmpDir, err := os.MkdirTemp("", "gantry_w8_codex_fs_*")
	must(err == nil, "mkdir temp")
	defer os.RemoveAll(tmpDir)
	if runtime.GOOS != "windows" {
		bsDot := filepath.Join(tmpDir, `foo\.`)
		must(os.WriteFile(bsDot, []byte("ok"), 0644) == nil, "write posix backslash-dot")
		must(os.RemoveAll(bsDot) == nil, "r2-b2 posix RemoveAll('foo\\.') must succeed")
		_, stErr := os.Stat(bsDot)
		must(os.IsNotExist(stErr), "r2-b2 posix file 'foo\\.' must be deleted")
	}
	srcDir := filepath.Join(tmpDir, "src")
	dstDir := filepath.Join(tmpDir, "dst")
	must(os.MkdirAll(srcDir, 0755) == nil, "mkdir src")
	must(os.MkdirAll(dstDir, 0755) == nil, "mkdir dst")
	must(os.WriteFile(filepath.Join(srcDir, "a.txt"), []byte("new"), 0644) == nil, "write src")
	must(os.WriteFile(filepath.Join(dstDir, "a.txt"), []byte("old"), 0644) == nil, "write dst")
	must(os.CopyFS(dstDir, os.DirFS(srcDir)) != nil, "item8 CopyFS must reject existing file")
	kept, rerr := os.ReadFile(filepath.Join(dstDir, "a.txt"))
	must(rerr == nil && string(kept) == "old", "item8 CopyFS must not overwrite existing file")

	// 10. Item 1, 4 & R2-B4: `synctest` bubble exit with non-firing timer + 2-waiter `Cond.Signal` durable handoff
	for iter := 0; iter < 5; iter++ {
		synctest.Test(new(testing.T), func(t *testing.T) {
			tm := time.AfterFunc(24*time.Hour, func() {})
			defer tm.Stop()
			var mu sync.Mutex
			cond := sync.NewCond(&mu)
			doneCount := 0
			for w := 0; w < 2; w++ {
				go func() {
					mu.Lock()
					cond.Wait()
					doneCount++
					mu.Unlock()
				}()
			}
			synctest.Wait()
			mu.Lock()
			cond.Signal()
			mu.Unlock()
			synctest.Wait()
			must(doneCount == 1, "r2-b4 2-waiter synctest Cond.Signal must wait for signaled waiter")
			mu.Lock()
			cond.Broadcast()
			mu.Unlock()
			synctest.Wait()
			must(doneCount == 2, "r2-b4 synctest Cond.Broadcast must wake remaining waiter")
		})
	}

	// 11. Item 3 & 6: Concurrent unbuffered channel handoff + concurrent `runtime.Callers`
	ch := make(chan int)
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		var pcs [8]uintptr
		for i := 0; i < 64; i++ {
			_ = runtime.Callers(0, pcs[:])
			ch <- i
		}
	}()
	go func() {
		defer wg.Done()
		var pcs [8]uintptr
		sum := 0
		for i := 0; i < 64; i++ {
			_ = runtime.Callers(0, pcs[:])
			sum += <-ch
		}
		must(sum == 63*64/2, "item3 unbuffered chan sum")
	}()
	wg.Wait()

	fmt.Println("WAVE8_CODEX_REGRESSIONS_OK")
}
