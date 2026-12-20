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

func makeGenMapPair[T any](m map[int]T) (int, T) {
	return len(m), m[1]
}

type RenBox[T any] struct{ V T }

func (b RenBox[U]) Split() (int, []U) { return 5, []U{b.V, b.V} }

var gPairA, gPairB = makeGlobalPair()
var gGenA, gGenB = makeGenPair(42)
var gGenMapA, gGenMapB = makeGenMapPair(map[int][]int{1: {7, 8}})
var gRenBox = RenBox[int]{V: 91}
var gRenA, gRenB = gRenBox.Split()

// Item 22 & R2-A22 & R3-A22: Named map literal + nested elided struct literal with field sharing global var name
type NamedMap map[int]int

func initKey() int { return 7 }

var gNamedMap = NamedMap{gMapKey: 99}
var gMapKey = initKey()

type ElidedStruct struct{ Field int }

var gElidedSlice = []ElidedStruct{{Field: 123}}
var gNestedElided = [][]ElidedStruct{{{Field: 77}}}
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
type GenBfsMid[T any] struct{ GenInner[T] }
type GenBfsOuter[T any] struct {
	*GenBfsMid[T]
	GenInner[T]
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

func mkAppendStr() string { return "hi" }

type Pair struct{ A, B int }

func must(cond bool, msg string) {
	if !cond {
		panic("FAIL: " + msg)
	}
}

func main() {
	// 1. Item 19 & R2-A19 & R3-A19: Multi-result globals + compound generic + renamed recv GC survival
	runtime.GC()
	runtime.GC()
	must(gPairA == 7 && len(gPairB) == 4 && gPairB[3] == 44, "item19 multi-result global GC")
	must(gGenA == 42 && len(gGenB) == 2 && gGenB[1] == 42, "r2-a19 generic multi-result global GC")
	must(gGenMapA == 1 && len(gGenMapB) == 2 && gGenMapB[1] == 8, "r3-a19 map-inferred generic multi-result global GC")
	must(gRenA == 5 && len(gRenB) == 2 && gRenB[0] == 91, "r3-a19 renamed-recv generic multi-result global GC")

	// 2. Item 22 & R2-A22 & R3-A22: Named map literal init order + nested elided struct literal
	must(gMapKey == 7 && gNamedMap[7] == 99 && gNamedMap[0] == 0, "item22 named map init order")
	must(len(gElidedSlice) == 1 && gElidedSlice[0].Field == 123 && Field == 999, "r2-a22 elided struct literal")
	must(len(gNestedElided) == 1 && len(gNestedElided[0]) == 1 && gNestedElided[0][0].Field == 77, "r3-a22 nested elided struct literal")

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
	s3 := append([]byte(mkAppendStr()), '!')
	must(string(s3) == "hi!", "r3-a18 append([]byte(str()))")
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
	bfs := GenBfsOuter[int]{GenBfsMid: nil, GenInner: GenInner[int]{Val: 777}}
	must(bfs.Get() == 777, "r3-a20 bfs shallowest generic method call")
	bfsFn := bfs.Get
	must(bfsFn() == 777, "r3-a21 bfs shallowest generic method value")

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

	// 10. Item 1, 4, R2-B4 & R3-B1: `synctest` bubble exit, one-shot callback `Reset`, & 2-waiter `Cond.Signal`
	for iter := 0; iter < 5; iter++ {
		synctest.Test(new(testing.T), func(t *testing.T) {
			tm := time.AfterFunc(24*time.Hour, func() {})
			defer tm.Stop()
			// R3-B1: One-shot timer resetting itself from inside its own callback MUST NOT hang bubble!
			fired := 0
			var selfReset *time.Timer
			selfReset = time.AfterFunc(10*time.Millisecond, func() {
				fired++
				if fired < 4 {
					selfReset.Reset(10 * time.Millisecond)
				}
			})
			time.Sleep(50 * time.Millisecond)
			synctest.Wait()
			must(fired == 4, "r3-b1 one-shot timer self-reset during callback")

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

	// 10b. R3-B7b & R3-B8: Zero-len Read on empty pipe returns (0, nil) without blocking;
	//      writing to read-only `/dev/null` and read-only regular file returns error!
	pr, pw, perr := os.Pipe()
	must(perr == nil, "r3-b7b os.Pipe")
	zrn, zrerr := pr.Read(nil)
	must(zrn == 0 && zrerr == nil, "r3-b7b zero-len Read(nil) on empty pipe must not block")
	zwn, zwerr := pw.Write(nil)
	must(zwn == 0 && zwerr == nil, "r3-b7b zero-len Write(nil) on pipe must succeed")
	pr.Close()
	pw.Close()
	if runtime.GOOS != "windows" {
		roNull, oerr := os.Open("/dev/null")
		must(oerr == nil, "r3-b8 open /dev/null rdonly")
		_, wnErr := roNull.Write([]byte("nope"))
		roNull.Close()
		must(wnErr != nil, "r3-b8 write to read-only /dev/null must return error")
		roPath := filepath.Join(tmpDir, "ro_reg.txt")
		must(os.WriteFile(roPath, []byte("abc"), 0644) == nil, "r3-b8 create ro_reg")
		roReg, rerr2 := os.Open(roPath)
		must(rerr2 == nil, "r3-b8 open ro_reg rdonly")
		wrN, wrErr := roReg.Write([]byte("nope"))
		roReg.Close()
		must(wrN == 0 && wrErr != nil, "r5-b8 write to read-only regular file must return (0, err)")

		// R5-B8: Mixed Read -> Write -> Read on O_RDWR file keeps exact OS + FILE* offset synchronized!
		rwPath := filepath.Join(tmpDir, "rw_sync.txt")
		must(os.WriteFile(rwPath, []byte("0123456789"), 0644) == nil, "r5-b8 create rw_sync")
		rwF, rwoErr := os.OpenFile(rwPath, os.O_RDWR, 0644)
		must(rwoErr == nil, "r5-b8 open rw_sync")
		var b4 [4]byte
		rn4, r4Err := rwF.Read(b4[:])
		must(rn4 == 4 && r4Err == nil && string(b4[:]) == "0123", "r5-b8 rw read head")
		wn4, w4Err := rwF.Write([]byte("ABCD"))
		must(wn4 == 4 && w4Err == nil, "r5-b8 rw write mid")
		var b2 [2]byte
		rn2, r2Err := rwF.Read(b2[:])
		must(rn2 == 2 && r2Err == nil && string(b2[:]) == "89", "r5-b8 rw read tail")
		must(rwF.Close() == nil, "r5-b8 close rw_sync")
		rwAll, rwaErr := os.ReadFile(rwPath)
		must(rwaErr == nil && string(rwAll) == "0123ABCD89", "r5-b8 rw final contents")

		// R6-B8: TWO concurrent writers on the SAME regular-file *os.File MUST NOT overwrite each other
		// (verifies per-stream `flockfile`/`_lock_file` serialization: total length == 2 * chunkSize!).
		concPath := filepath.Join(tmpDir, "conc_reg.bin")
		concF, coErr := os.Create(concPath)
		must(coErr == nil, "r6-b8 create conc_reg")
		const nChunks = 64
		const chunkLen = 1024
		const totalPerWriter = nChunks * chunkLen
		chunkA := make([]byte, chunkLen)
		chunkB := make([]byte, chunkLen)
		for i := range chunkA {
			chunkA[i] = 'A'
			chunkB[i] = 'B'
		}
		var cwg sync.WaitGroup
		var cErr1, cErr2 error
		cwg.Add(2)
		go func() {
			defer cwg.Done()
			for i := 0; i < nChunks; i++ {
				n, err := concF.Write(chunkA)
				if err != nil || n != chunkLen {
					cErr1 = fmt.Errorf("w1 iter %d n=%d err=%v", i, n, err)
					return
				}
			}
		}()
		go func() {
			defer cwg.Done()
			for i := 0; i < nChunks; i++ {
				n, err := concF.Write(chunkB)
				if err != nil || n != chunkLen {
					cErr2 = fmt.Errorf("w2 iter %d n=%d err=%v", i, n, err)
					return
				}
			}
		}()
		cwg.Wait()
		must(cErr1 == nil && cErr2 == nil, "r6-b8 concurrent regular-file writes must succeed")
		must(concF.Close() == nil, "r6-b8 close conc_reg")
		concAll, caErr := os.ReadFile(concPath)
		must(caErr == nil && len(concAll) == 2*totalPerWriter, "r6-b8 concurrent regular-file len == 2*chunkSize (zero lost writes)")
		countA, countB := 0, 0
		for _, b := range concAll {
			if b == 'A' {
				countA++
			} else if b == 'B' {
				countB++
			}
		}
		must(countA == totalPerWriter && countB == totalPerWriter, "r6-b8 exact A/B byte preservation")

		// R4-B7a: Large pipe write exceeding kernel pipe buffer MUST honor live concurrent SetWriteDeadline
		// and return partial bytes written + os.ErrDeadlineExceeded without hanging!
		pr2, pw2, perr2 := os.Pipe()
		must(perr2 == nil, "r4-b7a os.Pipe")
		big := make([]byte, 512*1024)
		for i := range big {
			big[i] = byte(i)
		}
		go func() {
			time.Sleep(80 * time.Millisecond)
			_ = pw2.SetWriteDeadline(time.Now())
		}()
		wnBig, wBigErr := pw2.Write(big)
		pr2.Close()
		pw2.Close()
		must(wnBig > 0 && wnBig < len(big) && os.IsTimeout(wBigErr), "r4-b7a large pipe write concurrent deadline + partial n")

		// R5-B7a: TWO concurrent writers racing on the SAME pipe MUST BOTH exit promptly on SetWriteDeadline
		// (verifies monotonic O_NONBLOCK with zero 2-writer toggle-off race & Darwin ARM64 non-variadic fcntl!).
		pr3, pw3, perr3 := os.Pipe()
		must(perr3 == nil, "r5-b7a os.Pipe 2-writer")
		var wwg sync.WaitGroup
		var errW1, errW2 error
		wwg.Add(2)
		go func() {
			defer wwg.Done()
			_, errW1 = pw3.Write(big)
		}()
		go func() {
			defer wwg.Done()
			_, errW2 = pw3.Write(big)
		}()
		go func() {
			time.Sleep(100 * time.Millisecond)
			_ = pw3.SetWriteDeadline(time.Now())
		}()
		wwg.Wait()
		pr3.Close()
		pw3.Close()
		must(os.IsTimeout(errW1) && os.IsTimeout(errW2), "r5-b7a 2 concurrent pipe writers must both time out")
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
