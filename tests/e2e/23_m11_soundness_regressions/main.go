package main

import (
	"fmt"
	"maps"
	"runtime"
)

var sink any

//go:noinline
func churnHeap(n int) {
	for i := 0; i < n; i++ {
		b := make([]byte, 16)
		b[0] = byte(i)
		sink = b
	}
}

// =========================================================================
// P0.1 — Interior-Pointer GC Reachability (`&b[1]`, subslices, substrings)
// =========================================================================
//go:noinline
func makeInteriorPtr() *byte {
	b := make([]byte, 32)
	b[1] = 42
	b[17] = 99
	return &b[1]
}

//go:noinline
func makeSubslice() []int {
	s := make([]int, 16)
	for i := range s {
		s[i] = 100 + i
	}
	return s[5:8]
}

//go:noinline
func makeSubstring() string {
	b := []byte("prefix-hello-world")
	return string(b)[7:12]
}

func testP01InteriorPtrs() {
	p := makeInteriorPtr()
	sub := makeSubslice()
	ss := makeSubstring()
	churnHeap(300000)
	runtime.GC()
	churnHeap(50000)
	if *p != 42 {
		panic(fmt.Sprintf("P0.1 FAIL: *p=%d want 42", *p))
	}
	if len(sub) != 3 || sub[0] != 105 || sub[1] != 106 || sub[2] != 107 {
		panic(fmt.Sprintf("P0.1 FAIL: sub=%v", sub))
	}
	if ss != "hello" {
		panic(fmt.Sprintf("P0.1 FAIL: ss=%q want hello", ss))
	}
	fmt.Println("P0.1 OK")
}

// =========================================================================
// P0.2 — Non-Escaping Slice Optimization Soundness (`&p[0]` & `go` async)
// =========================================================================
//go:noinline
func firstElemPtr(p []int) *int {
	return &p[0]
}

//go:noinline
func makeFromLocalArray() *int {
	a := [4]int{42, 43, 44, 45}
	return firstElemPtr(a[:])
}

//go:noinline
func clobberStack(depth int) int {
	var buf [64]int
	for i := range buf {
		buf[i] = 0x5a5a5a5a ^ (depth + i)
	}
	if depth <= 0 {
		return buf[0]
	}
	return buf[depth&63] + clobberStack(depth-1)
}

//go:noinline
func asyncSum(p []int, ch chan int) {
	ch <- p[0] + p[1]
}

//go:noinline
func launchAsyncSlice(ch chan int) {
	a := [2]int{11, 22}
	go asyncSum(a[:], ch)
}

func testP02SliceEscape() {
	p := makeFromLocalArray()
	_ = clobberStack(16)
	if *p != 42 {
		panic(fmt.Sprintf("P0.2 FAIL: *p=%d want 42", *p))
	}
	ch := make(chan int, 1)
	launchAsyncSlice(ch)
	_ = clobberStack(16)
	got := <-ch
	if got != 33 {
		panic(fmt.Sprintf("P0.2 FAIL: asyncSum=%d want 33", got))
	}
	fmt.Println("P0.2 OK")
}

// =========================================================================
// P0.3 — Parenthesized Induction Variable Mutation Must Not Elide BCE
// =========================================================================
func triggerParenAssignOOB() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	var a [1]int
	for i := 0; i < 1; i++ {
		(i) = 1
		a[i] = 42
	}
	return false
}

func triggerParenIncOOB() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	var a [1]int
	for i := 0; i < 1; i++ {
		((i))++
		a[i] = 42
	}
	return false
}

func testP03ParenBCE() {
	if !triggerParenAssignOOB() {
		panic("P0.3 FAIL: (i) = 1 did not panic on a[i]")
	}
	if !triggerParenIncOOB() {
		panic("P0.3 FAIL: ((i))++ did not panic on a[i]")
	}
	fmt.Println("P0.3 OK")
}

// =========================================================================
// P0.4 — Rooted Open-Coded Defer Args, Loop Defer Packs & Panic Payloads
// =========================================================================
//go:noinline
func openDeferCopyGC(dst []byte) {
	src := make([]byte, 8)
	src[0] = 'X'
	src[1] = 'Y'
	defer copy(dst, src)
	src = nil
	runtime.GC()
	churnHeap(10000)
	runtime.GC()
}

//go:noinline
func loopDeferArgGC(out *byte) {
	for i := 0; i < 1; i++ {
		b := make([]byte, 8)
		b[0] = 'Z'
		defer func(xs []byte) {
			*out = xs[0]
		}(b)
		b = nil
	}
	runtime.GC()
	churnHeap(10000)
	runtime.GC()
}

type panicBox struct {
	tag int
	msg string
}

//go:noinline
func panicPayloadSurvivesGC() (gotTag int, gotMsg string) {
	defer func() {
		runtime.GC()
		churnHeap(5000)
		runtime.GC()
		if r := recover(); r != nil {
			if pb, ok := r.(*panicBox); ok {
				gotTag = pb.tag
				gotMsg = pb.msg
			}
		}
	}()
	b := []byte("boom-payload")
	panic(&panicBox{tag: 777, msg: string(b)})
}

func testP04DeferAndPanicRoots() {
	dst := make([]byte, 8)
	openDeferCopyGC(dst)
	if dst[0] != 'X' || dst[1] != 'Y' {
		panic(fmt.Sprintf("P0.4 FAIL: open defer dst=%q", string(dst[:2])))
	}
	var out byte
	loopDeferArgGC(&out)
	if out != 'Z' {
		panic(fmt.Sprintf("P0.4 FAIL: loop defer out=%d want Z", out))
	}
	ptag, pmsg := panicPayloadSurvivesGC()
	if ptag != 777 || pmsg != "boom-payload" {
		panic(fmt.Sprintf("P0.4 FAIL: panic payload=(%d,%q)", ptag, pmsg))
	}
	fmt.Println("P0.4 OK")
}

// =========================================================================
// P0.5 — Pointer-Keyed Maps & `maps.Clone` Reachability
// =========================================================================
//go:noinline
func makeClonedPtrKeyMap() map[*int]int {
	p := new(int)
	*p = 42
	m := map[*int]int{p: 99}
	return maps.Clone(m)
}

func testP05PtrKeyMap() {
	m := makeClonedPtrKeyMap()
	runtime.GC()
	churnHeap(50000)
	runtime.GC()
	count := 0
	for k, v := range m {
		if *k != 42 || v != 99 {
			panic(fmt.Sprintf("P0.5 FAIL: *k=%d v=%d", *k, v))
		}
		count++
	}
	if count != 1 {
		panic(fmt.Sprintf("P0.5 FAIL: count=%d", count))
	}
	fmt.Println("P0.5 OK")
}

// =========================================================================
// P1 Regressions
// =========================================================================

// P1a: Nil promoted embedded interface panics recoverably
type P1Iface interface {
	M() int
}

type P1Embed struct {
	P1Iface
}

func triggerNilEmbedIface() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	var x P1Iface = P1Embed{}
	_ = x.M()
	return false
}

// P1b: Loop-deferred nil func & `defer close(nilChan)` panic recoverably
func triggerLoopDeferNilFunc() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	for i := 0; i < 1; i++ {
		var fn func()
		defer fn()
	}
	return false
}

func triggerDeferCloseNilChan() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	var ch chan int
	defer close(ch)
	return false
}

func triggerLoopDeferCloseNilChan() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	for i := 0; i < 1; i++ {
		var ch chan int
		defer close(ch)
	}
	return false
}

// P1c: Full interface method signature matching (param + return types)
type GenBox[T any] struct {
	v T
}

func (b GenBox[T]) M(x T) int {
	return 7
}

// P1d: Multi-result package `var` init dependency ordering
var pkgSum = pkgA + pkgB
var pkgA, pkgB = initPkgPair()

func initPkgPair() (int, int) {
	return 10, 20
}

// P1e: Variadic method-expression forwarding
type VariadicAcc struct {
	base int
}

func (a VariadicAcc) Sum(xs ...int) int {
	tot := a.base
	for _, x := range xs {
		tot += x
	}
	return tot
}

func makeAccArgs() (VariadicAcc, int, int) {
	return VariadicAcc{base: 100}, 20, 3
}

// P1f: Collision-free non-ASCII generic identifiers
type 甲 struct {
	v int
}

type 乙 struct {
	v int
}

func genericId[T any](x T) T {
	return x
}

func testP1Regressions() {
	if !triggerNilEmbedIface() {
		panic("P1a FAIL: nil embedded iface did not panic")
	}
	if !triggerLoopDeferNilFunc() {
		panic("P1b FAIL: loop defer nil func did not panic")
	}
	if !triggerDeferCloseNilChan() {
		panic("P1b FAIL: open defer close(nil) did not panic")
	}
	if !triggerLoopDeferCloseNilChan() {
		panic("P1b FAIL: loop defer close(nil) did not panic")
	}

	var boxed any = GenBox[int]{v: 1}
	if _, okBad := boxed.(interface{ M(string) int }); okBad {
		panic("P1c FAIL: GenBox[int].M(int) int matched interface{ M(string) int }")
	}
	if g, okGood := boxed.(interface{ M(int) int }); !okGood || g.M(5) != 7 {
		panic("P1c FAIL: GenBox[int].M(int) int did not match interface{ M(int) int }")
	}

	const u8 = uint8(1)
	if ^u8 != 254 {
		panic(fmt.Sprintf("P1 const FAIL: ^uint8(1)=%d want 254", ^u8))
	}
	const big = 1 << 100
	const sm = big >> 90
	if sm != 1024 {
		panic(fmt.Sprintf("P1 big const FAIL: sm=%d want 1024", sm))
	}

	if pkgSum != 30 || pkgA != 10 || pkgB != 20 {
		panic(fmt.Sprintf("P1d FAIL: pkgSum=%d pkgA=%d pkgB=%d", pkgSum, pkgA, pkgB))
	}

	if got := VariadicAcc.Sum(makeAccArgs()); got != 123 {
		panic(fmt.Sprintf("P1e FAIL: VariadicAcc.Sum=%d want 123", got))
	}

	a := genericId(甲{v: 11})
	b := genericId(乙{v: 22})
	if a.v != 11 || b.v != 22 {
		panic(fmt.Sprintf("P1f FAIL: a=%d b=%d", a.v, b.v))
	}
	fmt.Println("P1 OK")
}

func main() {
	testP01InteriorPtrs()
	testP02SliceEscape()
	testP03ParenBCE()
	testP04DeferAndPanicRoots()
	testP05PtrKeyMap()
	testP1Regressions()
	fmt.Println("ALL M11 SOUNDNESS REGRESSIONS PASSED")
}
