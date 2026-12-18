package main

import (
	"fmt"
	"maps"
	"runtime"
	"unsafe"
)

// P1/R2: Package-level `const iota = 7` shadows predeclared `iota`!
const iota = 7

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
// P0.2 — Non-Escaping Slice Optimization Soundness (`&p[0]`, `go`, param
//        shadowing, and implicit pointer-receiver method `p[0].Keep()`)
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

// R2 P0.2a: Package-level `useSlice` only indexes `p[0]`, but parameter `useSlice` retains `&p[0]`!
//go:noinline
func useSlice(p []int) {
	_ = p[0]
}

var savedShadowPtr *int

//go:noinline
func callShadowedUseSlice(useSlice func([]int)) {
	a := [1]int{88}
	useSlice(a[:])
}

// R2 P0.2b: Implicit pointer-receiver method call `p[0].Keep()`!
type Keeper struct {
	v int
}

var savedKeeper *Keeper

//go:noinline
func (k *Keeper) Keep() {
	savedKeeper = k
}

//go:noinline
func invokeKeeperOnSlice(p []Keeper) {
	p[0].Keep()
}

//go:noinline
func makeEscapedKeeper() {
	a := [1]Keeper{{v: 77}}
	invokeKeeperOnSlice(a[:])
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
	callShadowedUseSlice(func(xs []int) { savedShadowPtr = &xs[0] })
	_ = clobberStack(16)
	if savedShadowPtr == nil || *savedShadowPtr != 88 {
		panic("P0.2a FAIL: shadowed parameter slice dangled")
	}
	makeEscapedKeeper()
	_ = clobberStack(16)
	if savedKeeper == nil || savedKeeper.v != 77 {
		panic("P0.2b FAIL: pointer-receiver p[0].Keep() dangled")
	}
	fmt.Println("P0.2 OK")
}

// =========================================================================
// P0.3 — Parenthesized & `select`-Assigned IV Must Not Elide BCE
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

// R2 Blocker #1: `select { case (i) = <-ch: }; if i < 1 { continue }; a[i] = 42`!
func triggerSelectAssignOOB() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	var a [1]int
	ch := make(chan int, 1)
	ch <- 1
	for i := 0; i < 1; i++ {
		select {
		case (i) = <-ch:
		}
		if i < 1 {
			continue
		}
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
	if !triggerSelectAssignOOB() {
		panic("P0.3/R2 FAIL: select { case (i) = <-ch: } bypassed BCE!")
	}
	fmt.Println("P0.3 OK")
}

// =========================================================================
// P0.4 — Rooted Open/Loop Defer Args, Construction-Time Pack Root,
//        Panic Payloads & >48 Shadow-Frame Roots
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

//go:noinline
func makeIntPtr(v int) *int {
	p := new(int)
	*p = v
	return p
}

//go:noinline
func forceGCAndChurn() int {
	runtime.GC()
	churnHeap(20000)
	runtime.GC()
	return 1
}

// R2 P0.4a: Explicit `runtime.GC()` during loop-defer argument evaluation!
//go:noinline
func loopDeferMidConstructionGC(out *int) {
	for i := 0; i < 1; i++ {
		defer func(p *int, tag int) {
			*out = *p + tag
		}(makeIntPtr(55), forceGCAndChurn())
	}
}

// R2 P0.4b: 56 distinct live local pointer roots in ONE function (>48 old shadow-frame cap!)
//go:noinline
func testOver48ShadowRoots() int {
	p00 := makeIntPtr(1)
	p01 := makeIntPtr(2)
	p02 := makeIntPtr(3)
	p03 := makeIntPtr(4)
	p04 := makeIntPtr(5)
	p05 := makeIntPtr(6)
	p06 := makeIntPtr(7)
	p07 := makeIntPtr(8)
	p08 := makeIntPtr(9)
	p09 := makeIntPtr(10)
	p10 := makeIntPtr(11)
	p11 := makeIntPtr(12)
	p12 := makeIntPtr(13)
	p13 := makeIntPtr(14)
	p14 := makeIntPtr(15)
	p15 := makeIntPtr(16)
	p16 := makeIntPtr(17)
	p17 := makeIntPtr(18)
	p18 := makeIntPtr(19)
	p19 := makeIntPtr(20)
	p20 := makeIntPtr(21)
	p21 := makeIntPtr(22)
	p22 := makeIntPtr(23)
	p23 := makeIntPtr(24)
	p24 := makeIntPtr(25)
	p25 := makeIntPtr(26)
	p26 := makeIntPtr(27)
	p27 := makeIntPtr(28)
	p28 := makeIntPtr(29)
	p29 := makeIntPtr(30)
	p30 := makeIntPtr(31)
	p31 := makeIntPtr(32)
	p32 := makeIntPtr(33)
	p33 := makeIntPtr(34)
	p34 := makeIntPtr(35)
	p35 := makeIntPtr(36)
	p36 := makeIntPtr(37)
	p37 := makeIntPtr(38)
	p38 := makeIntPtr(39)
	p39 := makeIntPtr(40)
	p40 := makeIntPtr(41)
	p41 := makeIntPtr(42)
	p42 := makeIntPtr(43)
	p43 := makeIntPtr(44)
	p44 := makeIntPtr(45)
	p45 := makeIntPtr(46)
	p46 := makeIntPtr(47)
	p47 := makeIntPtr(48)
	p48 := makeIntPtr(49)
	p49 := makeIntPtr(50)
	p50 := makeIntPtr(51)
	p51 := makeIntPtr(52)
	p52 := makeIntPtr(53)
	p53 := makeIntPtr(54)
	p54 := makeIntPtr(55)
	p55 := makeIntPtr(56)
	runtime.GC()
	churnHeap(30000)
	runtime.GC()
	return *p00 + *p01 + *p02 + *p03 + *p04 + *p05 + *p06 + *p07 +
		*p08 + *p09 + *p10 + *p11 + *p12 + *p13 + *p14 + *p15 +
		*p16 + *p17 + *p18 + *p19 + *p20 + *p21 + *p22 + *p23 +
		*p24 + *p25 + *p26 + *p27 + *p28 + *p29 + *p30 + *p31 +
		*p32 + *p33 + *p34 + *p35 + *p36 + *p37 + *p38 + *p39 +
		*p40 + *p41 + *p42 + *p43 + *p44 + *p45 + *p46 + *p47 +
		*p48 + *p49 + *p50 + *p51 + *p52 + *p53 + *p54 + *p55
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
	midOut := 0
	loopDeferMidConstructionGC(&midOut)
	if midOut != 56 {
		panic(fmt.Sprintf("P0.4a FAIL: mid-construction defer GC out=%d want 56", midOut))
	}
	if sum56 := testOver48ShadowRoots(); sum56 != 56*57/2 {
		panic(fmt.Sprintf("P0.4b FAIL: >48 roots sum=%d want %d", sum56, 56*57/2))
	}
	ptag, pmsg := panicPayloadSurvivesGC()
	if ptag != 777 || pmsg != "boom-payload" {
		panic(fmt.Sprintf("P0.4 FAIL: panic payload=(%d,%q)", ptag, pmsg))
	}
	fmt.Println("P0.4 OK")
}

// =========================================================================
// P0.5 — Pointer-Keyed, `unsafe.Pointer`-Keyed & Struct-Ptr-Keyed Maps + Clone
// =========================================================================
//go:noinline
func makeClonedPtrKeyMap() map[*int]int {
	p := makeIntPtr(42)
	m := map[*int]int{p: 99}
	return maps.Clone(m)
}

//go:noinline
func makeClonedUnsafePtrKeyMap() map[unsafe.Pointer]int {
	p := makeIntPtr(63)
	m := map[unsafe.Pointer]int{unsafe.Pointer(p): 101}
	return maps.Clone(m)
}

type PtrStructKey struct {
	Tag string
	P   *int
}

//go:noinline
func makeClonedStructPtrKeyMap() map[PtrStructKey]int {
	p := makeIntPtr(84)
	// Odd-length string "abc" exercises 8-byte alignment padding before pointer field `P`!
	m := map[PtrStructKey]int{{Tag: "abc", P: p}: 202}
	return maps.Clone(m)
}

func testP05PtrKeyMap() {
	m1 := makeClonedPtrKeyMap()
	m2 := makeClonedUnsafePtrKeyMap()
	m3 := makeClonedStructPtrKeyMap()
	runtime.GC()
	churnHeap(50000)
	runtime.GC()
	c1 := 0
	for k, v := range m1 {
		if *k != 42 || v != 99 {
			panic(fmt.Sprintf("P0.5 FAIL: *k=%d v=%d", *k, v))
		}
		c1++
	}
	c2 := 0
	for k, v := range m2 {
		if *(*int)(k) != 63 || v != 101 {
			panic(fmt.Sprintf("P0.5/unsafe FAIL: *k=%d v=%d", *(*int)(k), v))
		}
		c2++
	}
	c3 := 0
	for k, v := range m3 {
		if k.Tag != "abc" || k.P == nil || *k.P != 84 || v != 202 {
			panic(fmt.Sprintf("P0.5/struct FAIL: tag=%q *P=%d v=%d", k.Tag, *k.P, v))
		}
		c3++
	}
	if c1 != 1 || c2 != 1 || c3 != 1 {
		panic(fmt.Sprintf("P0.5 FAIL: counts=%d,%d,%d", c1, c2, c3))
	}
	fmt.Println("P0.5 OK")
}

// =========================================================================
// P1 & R2 Residual Regressions
// =========================================================================

// P1a: Nil promoted embedded interface & nil outer receiver `(*P1Embed)(nil)` panic recoverably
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

func triggerNilOuterEmbedIface() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	var x P1Iface = (*P1Embed)(nil)
	_ = x.M()
	return false
}

// P1b: Loop-deferred nil func, parenthesized `defer (fn)()`, & `defer close(nilChan)`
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

func triggerLoopDeferParenNilFunc() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	for i := 0; i < 1; i++ {
		var fn func()
		defer (fn)()
	}
	return false
}

func runLoopDeferParenFunc() (ran int) {
	for i := 0; i < 1; i++ {
		fn := func() { ran = 99 }
		defer (fn)()
	}
	return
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

// P1c: Full interface method signature matching (including deep `****int` vs `****string`!)
type GenBox[T any] struct {
	v T
}

func (b GenBox[T]) M(x T) int {
	return 7
}

type DeepInt struct{}

func (DeepInt) M(p ****int) int {
	return 19
}

type RecIfaceType interface {
	Underlying() RecIfaceType
	String() string
}
type RecIfaceAlias = RecIfaceType
type RecIfaceObj interface {
	Type() RecIfaceType
}
type recIfaceBase struct{ t RecIfaceType }

func (b *recIfaceBase) Type() RecIfaceAlias { return b.t }

type recIfaceNode struct{ recIfaceBase }

func (n *recIfaceNode) Underlying() RecIfaceType { return n }
func (n *recIfaceNode) String() string           { return "rec-node" }

// P1d: Direct & transitive multi-result package `var` init dependency ordering
var pkgSum = pkgA + pkgB
var pkgA, pkgB = initPkgPair()

func initPkgPair() (int, int) {
	return 10, 20
}

var transX = readTransA()
var transA, transB = initTransPair()

func readTransA() int {
	return transA + 1
}

func initTransPair() (int, int) {
	return 110, 220
}

// P1e: Variadic concrete & interface method-expression forwarding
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

type VariadicIface interface {
	Sum(xs ...int) int
}

func makeIfaceAccArgs() (VariadicIface, int, int) {
	return VariadicAcc{base: 200}, 30, 4
}

// P1f: Collision-free non-ASCII & escape-delimiter generic identifiers
type 甲 struct {
	v int
}

type 乙 struct {
	v int
}

type é struct {
	v int
}

type _uc3__ua9_ struct {
	v int
}

func genericId[T any](x T) T {
	return x
}

func testP1Regressions() {
	if !triggerNilEmbedIface() {
		panic("P1a FAIL: nil embedded iface did not panic")
	}
	if !triggerNilOuterEmbedIface() {
		panic("P1a/R2 FAIL: (*P1Embed)(nil) did not panic")
	}
	if !triggerLoopDeferNilFunc() {
		panic("P1b FAIL: loop defer nil func did not panic")
	}
	if !triggerLoopDeferParenNilFunc() {
		panic("P1b/R2 FAIL: loop defer (nilFn)() did not panic")
	}
	if runLoopDeferParenFunc() != 99 {
		panic("P1b/R2 FAIL: loop defer (fn)() produced empty thunk")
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
	var deep any = DeepInt{}
	if _, okBad := deep.(interface{ M(****string) int }); okBad {
		panic("P1c/R2 FAIL: M(****int) collapsed with M(****string)")
	}
	if d, okGood := deep.(interface{ M(****int) int }); !okGood || d.M(nil) != 19 {
		panic("P1c/R2 FAIL: M(****int) did not match")
	}
	rn := &recIfaceNode{}
	rn.t = rn
	var robj RecIfaceObj = rn
	if robj.Type() == nil || robj.Type().Underlying().String() != "rec-node" {
		panic("P1c/R2 FAIL: recursive interface itab dispatch failed")
	}
	var anyObj any = rn
	if _, okUnnamed := anyObj.(interface{ Type() interface{ Underlying() RecIfaceType; String() string } }); okUnnamed {
		panic("P1c/R2 FAIL: named interface RecIfaceType matched unnamed interface")
	}

	const u8 = uint8(1)
	if ^u8 != 254 {
		panic(fmt.Sprintf("P1 const FAIL: ^uint8(1)=%d want 254", ^u8))
	}
	const u8Plus0 = ^(u8 + 0)
	if u8Plus0 != 254 {
		panic(fmt.Sprintf("P1/R2 const FAIL: ^(u8+0)=%d want 254", u8Plus0))
	}
	const pkgIotaLocal = iota
	if iota != 7 || pkgIotaLocal != 7 {
		panic(fmt.Sprintf("P1/R2 iota FAIL: iota=%d local=%d want 7", iota, pkgIotaLocal))
	}
	const big = 1 << 100
	const sm = big >> 90
	if sm != 1024 {
		panic(fmt.Sprintf("P1 big const FAIL: sm=%d want 1024", sm))
	}

	if pkgSum != 30 || pkgA != 10 || pkgB != 20 {
		panic(fmt.Sprintf("P1d FAIL: pkgSum=%d pkgA=%d pkgB=%d", pkgSum, pkgA, pkgB))
	}
	if transX != 111 || transA != 110 || transB != 220 {
		panic(fmt.Sprintf("P1d/R2 FAIL: transX=%d transA=%d transB=%d", transX, transA, transB))
	}

	if got := VariadicAcc.Sum(makeAccArgs()); got != 123 {
		panic(fmt.Sprintf("P1e FAIL: VariadicAcc.Sum=%d want 123", got))
	}
	if got := VariadicIface.Sum(makeIfaceAccArgs()); got != 234 {
		panic(fmt.Sprintf("P1e/R2 FAIL: VariadicIface.Sum=%d want 234", got))
	}

	a := genericId(甲{v: 11})
	b := genericId(乙{v: 22})
	c := genericId(é{v: 33})
	d := genericId(_uc3__ua9_{v: 44})
	if a.v != 11 || b.v != 22 || c.v != 33 || d.v != 44 {
		panic(fmt.Sprintf("P1f FAIL: %d %d %d %d", a.v, b.v, c.v, d.v))
	}
	fmt.Println("P1 OK")
}

// =========================================================================
// R3 Regressions (#6–#12): >512B Map Keys, Shadowed Builtins, Range-Func Defer,
// ForRange LHS Side-Effect, Shadowed Loop Defer, Type-Level `iota`, Shadowed Global Dep
// =========================================================================

// #6 (`05-gantry P0-14`): >512B composite & >256B interface map keys MUST NOT truncate!
type BigCompositeKey struct {
	S [32]string
	P *int
}

//go:noinline
func makeBigCompositeMaps() (map[BigCompositeKey]int, map[any]int, *int, *int) {
	p1 := makeIntPtr(111)
	p2 := makeIntPtr(222)
	var k1, k2 BigCompositeKey
	for i := 0; i < 32; i++ {
		k1.S[i] = "x"
		k2.S[i] = "x"
	}
	k1.P = p1
	k2.P = p2
	mStruct := maps.Clone(map[BigCompositeKey]int{k1: 1001, k2: 2002})
	mAny := maps.Clone(map[any]int{k1: 3003, k2: 4004})
	return mStruct, mAny, p1, p2
}

// #7 (P0.2): Package-level shadowed builtin `cap` AND callee-local shadowed `len`
var savedShadowCap []int
var savedShadowCalleeLen []int

//go:noinline
func cap(p []int) int {
	savedShadowCap = p
	return 1
}

//go:noinline
func escapeViaPkgShadowedCap() {
	a := [1]int{73}
	_ = cap(a[:])
}

//go:noinline
func calleeShadowsLen(p []int) int {
	len := func(s []int) int {
		savedShadowCalleeLen = s
		return 1
	}
	return len(p)
}

var savedShortDefLen []int

//go:noinline
func retainSliceForLen(s []int) int {
	savedShortDefLen = s
	return 1
}

//go:noinline
func calleeShortDefineLen(p []int) int {
	len := retainSliceForLen
	return len(p)
}

//go:noinline
func escapeViaCalleeShadowedLen() {
	a := [1]int{85}
	_ = calleeShadowsLen(a[:])
	b := [1]int{97}
	_ = calleeShortDefineLen(b[:])
}

// #8 (P0.3): ForRange LHS side-effect (`for dst[bumpIdx(&i)] = range xs {}`)
//go:noinline
func bumpIdx(p *int) int {
	*p = 1
	return 0
}

func triggerForRangeLHSSideEffectOOB() (panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	var a [1]int
	var dst [2]int
	xs := []int{7}
	for i := 0; i < 1; i++ {
		for dst[bumpIdx(&i)] = range xs {
		}
		a[i] = 42
	}
	_ = dst[0]
	return false
}

// #9 (P0.4): `defer use(new(int), forceGC())` inside range-over-func yield function
func oneShotSeq(yield func(int) bool) {
	if !yield(1) {
		return
	}
}

//go:noinline
func runRangeFuncDeferPackRooting() (got int) {
	for range oneShotSeq {
		defer func(p *int, _ int) {
			got = *p
		}(makeIntPtr(91), forceGCAndChurn())
	}
	return got
}

// #10 (Loop defer): Shadowed builtin `println` in loop `defer (println)()`
func runShadowedLoopDeferPrintln() int {
	hit := 0
	println := func() {
		hit++
	}
	func() {
		for i := 0; i < 2; i++ {
			defer (println)()
		}
	}()
	return hit
}

// #11 (Constants): `const iota = 7; type IotaArr [iota]int` + float/complex/big const eval
type IotaArr [iota]int

const iotaFloat float64 = iota
const iotaComplex complex128 = iota + 1i
const bigShiftConst = 1 << 70
const bigShiftFloat float64 = bigShiftConst
const bigShiftComplex complex128 = bigShiftConst + 1i

// #12 (Global ordering): Transitive helper dep when intermediate param shadows target
// AND non-cyclic init when param shadows another package helper name (`readCycleY`)!
var shadX = shadCaller(0)
var shadA = initShadA()

func shadCaller(shadA int) int {
	_ = shadA
	return readShadA()
}

func readShadA() int {
	return shadA
}

func initShadA() int {
	return 314
}

var cycleY = readCycleX()
var cycleX = callShadowedHelper(func() int { return 77 })

func callShadowedHelper(readCycleY func() int) int {
	return readCycleY()
}

func readCycleX() int {
	return cycleX
}

func readCycleY() int {
	return cycleY
}

// R6#1: Ordinary `:=` LHS declaration idents MUST NOT trigger package-helper traversal (no false cycle),
// while `:=` RHS MUST still evaluate in the previous environment!
var r6DefY = r6ReadDefX()
var r6DefX = r6LocalShadowHelper()

func r6LocalShadowHelper() int {
	r6ReadDefY := func() int { return 88 }
	return r6ReadDefY()
}

func r6ReadDefX() int { return r6DefX }
func r6ReadDefY() int { return r6DefY }

var r6RhsFirst = r6RhsUsesPrevEnv()
var r6RhsSecond = initR6RhsSecond()

func r6RhsUsesPrevEnv() int {
	r6RhsSecond := r6RhsSecond + 1
	return r6RhsSecond
}

func initR6RhsSecond() int { return 120 }

// R6#2: `ForRange` bindings MUST NOT leak to subsequent sibling statements, AND the range
// expression (`for x := range x`) MUST evaluate in the outer environment before `x` binds!
var r6RangeAfter = r6RangeNoLeak()
var r6RangeK = initR6RangeK()
var r6RangeV = initR6RangeV()

func r6RangeNoLeak() int {
	xs := []int{10}
	for r6RangeK, r6RangeV := range xs {
		_, _ = r6RangeK, r6RangeV
	}
	return r6RangeK + r6RangeV
}

func initR6RangeK() int { return 200 }
func initR6RangeV() int { return 30 }

var r6RangeSelf = r6RangeSelfExpr()
var r6RangeSrc = initR6RangeSrc()

func r6RangeSelfExpr() int {
	sum := 0
	for r6RangeSrc := range r6RangeSrc {
		sum += r6RangeSrc + 1
	}
	return sum
}

func initR6RangeSrc() []int { return []int{5, 6} }

// R6#2: `TypeSwitch` guard (`switch x := x.(type)`) MUST evaluate BEFORE introducing `x`,
// cases MUST see shadowed `x`, and subsequent sibling statements MUST see outer `x`!
var r6TsGuardUse = r6TypeSwitchGuard()
var r6TsGuard any = initR6TsGuard()

func r6TypeSwitchGuard() int {
	switch r6TsGuard := r6TsGuard.(type) {
	case int:
		return r6TsGuard + 5
	default:
		return -1
	}
}

func initR6TsGuard() any { return 40 }

var r6TsAfter = r6TypeSwitchSiblingNoLeak()
var r6TsAfterVal = initR6TsAfterVal()

func r6TypeSwitchSiblingNoLeak() int {
	var v any = 1
	switch r6TsAfterVal := v.(type) {
	case int:
		_ = r6TsAfterVal
	}
	return r6TsAfterVal
}

func initR6TsAfterVal() int { return 55 }

var r6TsCycleY = r6ReadTsCycleX()
var r6TsCycleX = r6TypeSwitchCaseShadow()

func r6TypeSwitchCaseShadow() int {
	var v any = func() int { return 66 }
	switch r6ReadTsCycleY := v.(type) {
	case func() int:
		return r6ReadTsCycleY()
	}
	return 0
}

func r6ReadTsCycleX() int { return r6TsCycleX }
func r6ReadTsCycleY() int { return r6TsCycleY }

func testR3Regressions() {
	// #6: >512B composite & >256B interface keys survive GC and stay distinct on `P`
	mStruct, mAny, p1, p2 := makeBigCompositeMaps()
	runtime.GC()
	churnHeap(50000)
	runtime.GC()
	if len(mStruct) != 2 || len(mAny) != 2 {
		panic(fmt.Sprintf("R3#6 FAIL: truncated map len struct=%d any=%d", len(mStruct), len(mAny)))
	}
	var lk1, lk2 BigCompositeKey
	for i := 0; i < 32; i++ {
		lk1.S[i] = "x"
		lk2.S[i] = "x"
	}
	lk1.P = p1
	lk2.P = p2
	if mStruct[lk1] != 1001 || mStruct[lk2] != 2002 || mAny[lk1] != 3003 || mAny[lk2] != 4004 {
		panic(fmt.Sprintf("R3#6 FAIL: lookup mismatch %d %d %d %d", mStruct[lk1], mStruct[lk2], mAny[lk1], mAny[lk2]))
	}
	sumP := 0
	for k := range mStruct {
		if k.P == nil {
			panic("R3#6 FAIL: nil P after deserialization")
		}
		sumP += *k.P
	}
	if sumP != 333 {
		panic(fmt.Sprintf("R3#6 FAIL: deserialized *P sum=%d want 333", sumP))
	}

	// #7: Shadowed builtins must not permit stack-backed slice escape
	escapeViaPkgShadowedCap()
	escapeViaCalleeShadowedLen()
	clobberStack(64)
	if savedShadowCap[0] != 73 || savedShadowCalleeLen[0] != 85 || savedShortDefLen[0] != 97 {
		panic(fmt.Sprintf("R3#7 FAIL: shadowed builtin escape cap=%d len=%d short=%d", savedShadowCap[0], savedShadowCalleeLen[0], savedShortDefLen[0]))
	}

	// #8: ForRange LHS side-effect must invalidate BCE and panic recoverably
	if !triggerForRangeLHSSideEffectOOB() {
		panic("R3#8 FAIL: ForRange LHS side-effect OOB did not panic")
	}

	// #9 & R4#5: Range-over-func defer pack rooting + distinct iteration scope (`for x := range seq`)
	if got := runRangeFuncDeferPackRooting(); got != 91 {
		panic(fmt.Sprintf("R3#9 FAIL: range-over-func defer arg=%d want 91", got))
	}
	outerX := 42
	for outerX := range oneShotSeq {
		if outerX != 1 {
			panic(fmt.Sprintf("R4#5 FAIL: inner outerX=%d want 1", outerX))
		}
		outerX = 999
	}
	if outerX != 42 {
		panic(fmt.Sprintf("R4#5 FAIL: outer captured x overwritten to %d want 42", outerX))
	}

	// #10: Loop `defer (println)()` must invoke local shadowed `println`
	if hits := runShadowedLoopDeferPrintln(); hits != 2 {
		panic(fmt.Sprintf("R3#10 FAIL: shadowed loop defer println hits=%d want 2", hits))
	}

	// #11 & R4#6: Package `const iota = 7` + big-int (`1 << 70`) float/complex const eval
	var ia IotaArr
	if len(ia) != 7 || iotaFloat != 7.0 || real(iotaComplex) != 7.0 || imag(iotaComplex) != 1.0 {
		panic(fmt.Sprintf("R3#11 FAIL: len=%d f=%v c=%v", len(ia), iotaFloat, iotaComplex))
	}
	if bigShiftFloat < 1e20 || real(bigShiftComplex) != bigShiftFloat || imag(bigShiftComplex) != 1.0 {
		panic(fmt.Sprintf("R4#6 FAIL: bigShiftFloat=%v bigShiftComplex=%v", bigShiftFloat, bigShiftComplex))
	}

	// #12 & R4#7: Parameter shadowing must preserve transitive global dep AND avoid false helper cycles
	if shadX != 314 || shadA != 314 || cycleX != 77 || cycleY != 77 || readCycleY() != 77 {
		panic(fmt.Sprintf("R3#12 FAIL: shadX=%d shadA=%d cycleX=%d cycleY=%d", shadX, shadA, cycleX, cycleY))
	}
	// R6#1 & R6#2: `:=` LHS declaration skip + RHS prev env + ForRange/TypeSwitch exact block scoping
	if r6DefX != 88 || r6DefY != 88 || r6ReadDefY() != 88 {
		panic(fmt.Sprintf("R6#1 FAIL: r6DefX=%d r6DefY=%d", r6DefX, r6DefY))
	}
	if r6RhsFirst != 121 || r6RhsSecond != 120 {
		panic(fmt.Sprintf("R6#1 RHS FAIL: r6RhsFirst=%d r6RhsSecond=%d", r6RhsFirst, r6RhsSecond))
	}
	if r6RangeAfter != 230 || r6RangeSelf != 3 {
		panic(fmt.Sprintf("R6#2 Range FAIL: r6RangeAfter=%d r6RangeSelf=%d", r6RangeAfter, r6RangeSelf))
	}
	if r6TsGuardUse != 45 || r6TsAfter != 55 || r6TsCycleX != 66 || r6TsCycleY != 66 || r6ReadTsCycleY() != 66 {
		panic(fmt.Sprintf("R6#2 TypeSwitch FAIL: guard=%d after=%d cx=%d cy=%d", r6TsGuardUse, r6TsAfter, r6TsCycleX, r6TsCycleY))
	}
	fmt.Println("R3 OK")
}

// =========================================================================
// Wave 1 Soundness: GC + defer/recover + Inlined Cold-GC Helpers + clear + SROA
// =========================================================================
type wave1Node struct {
	val int
	tag string
}

func wave1ColdGCHelper(n *wave1Node, triggerGC bool, doPanic bool) *wave1Node {
	if triggerGC {
		runtime.GC()
		churnHeap(15000)
		runtime.GC()
	}
	if doPanic {
		var nilPtr *wave1Node
		return nilPtr.selfPtr()
	}
	return n
}

func (n *wave1Node) selfPtr() *wave1Node {
	return &wave1Node{val: n.val, tag: n.tag}
}

func wave1UnwindOnlyHelper(xs []int, idx int) (int, int) {
	return xs[idx], xs[idx] + 1
}

//go:noinline
func wave1DeferRecoverWithInlinedColdGC(triggerPanic bool) (gotVal int, gotTag string, recovered bool) {
	keep := &wave1Node{val: 321, tag: string([]byte("keep-alive-node"))}
	defer func() {
		runtime.GC()
		churnHeap(15000)
		runtime.GC()
		if r := recover(); r != nil {
			recovered = true
			gotVal = keep.val
			gotTag = keep.tag
		}
	}()
	local := &wave1Node{val: 654, tag: string([]byte("inlined-cold-gc"))}
	res := wave1ColdGCHelper(local, true, triggerPanic)
	if !triggerPanic {
		gotVal = res.val + keep.val
		gotTag = res.tag + ":" + keep.tag
	}
	return
}

//go:noinline
func wave1DeferRecoverUnwindOnlyOOB() (gotVal int, recovered bool) {
	keep := makeIntPtr(909)
	defer func() {
		runtime.GC()
		churnHeap(15000)
		runtime.GC()
		if r := recover(); r != nil {
			recovered = true
			gotVal = *keep
		}
	}()
	xs := []int{10, 20}
	a, b := wave1UnwindOnlyHelper(xs, 5)
	return a + b, false
}

type wave1Pair12 struct {
	a uint32
	b uint32
	c uint32
}

//go:noinline
func wave1SroaLocalAggregates(n int) uint64 {
	var acc uint64
	buf := []uint32{1, 2, 3, 4, 5, 6, 7, 8}
	for i := 0; i < n; i++ {
		sub := buf[i&3 : (i&3)+4]
		p := wave1Pair12{a: sub[0], b: sub[1], c: sub[2] + uint32(i)}
		if (i & 1) == 0 {
			p.b += p.a
		} else {
			p.c ^= p.b
		}
		acc += uint64(p.a) + uint64(p.b)*3 + uint64(p.c)*7 + uint64(len(sub))
	}
	return acc
}

func testWave1Soundness() {
	// 1. Inlined cold-GC helper under GC stress (normal path + panic/recover path)
	v1, t1, rec1 := wave1DeferRecoverWithInlinedColdGC(false)
	if rec1 || v1 != 975 || t1 != "inlined-cold-gc:keep-alive-node" {
		panic(fmt.Sprintf("Wave1 A1 normal FAIL: v=%d t=%q rec=%v", v1, t1, rec1))
	}
	v2, t2, rec2 := wave1DeferRecoverWithInlinedColdGC(true)
	if !rec2 || v2 != 321 || t2 != "keep-alive-node" {
		panic(fmt.Sprintf("Wave1 A1 recover FAIL: v=%d t=%q rec=%v", v2, t2, rec2))
	}
	// 2. Unwind-only panic_rterr + ret_buf helper called from defer/recover with GC stress
	v3, rec3 := wave1DeferRecoverUnwindOnlyOOB()
	if !rec3 || v3 != 909 {
		panic(fmt.Sprintf("Wave1 A1 unwind-only FAIL: v=%d rec=%v", v3, rec3))
	}
	// 3. A2 clear(slice) & clear(map) across all edge cases
	var nilSl []int
	clear(nilSl)
	emptySl := make([]int, 0, 8)
	clear(emptySl)
	zstSl := make([]struct{}, 16)
	clear(zstSl)
	nums := []int{10, 20, 30, 40, 50}
	clear(nums[1:4])
	if nums[0] != 10 || nums[1] != 0 || nums[2] != 0 || nums[3] != 0 || nums[4] != 50 {
		panic(fmt.Sprintf("Wave1 A2 subslice clear FAIL: %v", nums))
	}
	ptrs := []*int{makeIntPtr(11), makeIntPtr(22)}
	clear(ptrs)
	if ptrs[0] != nil || ptrs[1] != nil {
		panic("Wave1 A2 ptr slice clear FAIL")
	}
	nodes := []wave1Node{{val: 1, tag: "a"}, {val: 2, tag: "b"}}
	clear(nodes[:1])
	if nodes[0].val != 0 || nodes[0].tag != "" || nodes[1].val != 2 || nodes[1].tag != "b" {
		panic("Wave1 A2 struct slice clear FAIL")
	}
	cm := map[string]int{"x": 1, "y": 2}
	clear(cm)
	if len(cm) != 0 {
		panic("Wave1 A2 map clear FAIL")
	}
	// 4. A3 non-escaping aggregate SROA correctness
	if got := wave1SroaLocalAggregates(32); got != 5120 {
		panic(fmt.Sprintf("Wave1 A3 SROA FAIL: got=%d want 5120", got))
	}
	fmt.Println("Wave1 OK")
}

type wave2ASummer interface {
	AddVal(delta int) int
}

type wave2ABox struct {
	id   int
	nums []int
	next *wave2ABox
}

func (b *wave2ABox) AddVal(delta int) int {
	return b.id + b.nums[0] + delta
}

type wave2AValueStruct struct {
	tag   int
	ptr   *wave2ABox
	slice []int
	label string
}

//go:noinline
func wave2AChurnAndGC(rounds int) int {
	sink := 0
	for r := 0; r < rounds; r++ {
		tmp := make([]int, 64)
		tmp[0] = r + 1
		tmp[63] = r * 3
		box := &wave2ABox{id: r, nums: tmp}
		sink += box.nums[0] ^ box.nums[63]
	}
	runtime.GC()
	runtime.GC()
	return sink
}

//go:noinline
func wave2ALoopWithColdGC(n int, trigger1 int, trigger2 int, earlyExit int) int {
	// Non-escaping pointer, slice, nested slice, interface, and struct-with-pointers locals!
	// Under Wave 2A, NONE of these are address-taken by GcShadowFrame; they are register-promoted
	// by Kova SROA+mem2reg and spilled ONLY on the cold `runtime.GC()` branch!
	head := &wave2ABox{
		id:   100,
		nums: []int{11, 22, 33, 44},
		next: &wave2ABox{id: 200, nums: []int{55, 66}},
	}
	vals := make([]int, 8)
	for j := 0; j < len(vals); j++ {
		vals[j] = (j + 1) * 7
	}
	nested := [][]int{
		{3, 5, 7},
		{11, 13, 17},
	}
	var iface wave2ASummer = head
	var anyVal any = head.next
	st := wave2AValueStruct{
		tag:   9,
		ptr:   head,
		slice: []int{101, 202, 303},
		label: fmt.Sprintf("w2a-%d", n),
	}

	acc := 0
	for i := 0; i < n; i++ {
		if i == earlyExit {
			// Fast-path early return before any cold GC safepoint runs!
			return acc + vals[0] + head.id + len(st.label)
		}
		if i == trigger1 || i == trigger2 {
			// Cold safepoint branch: heavy churn + explicit GC while all locals above are live!
			_ = wave2AChurnAndGC(40)
			if i == trigger1 {
				// Also test mutable local reassignment across cold GC!
				head = head.next
				iface = head
				vals = append(vals, i+900)
			}
		}
		acc += vals[i&7] + nested[i&1][i%3] + head.nums[i&1] + st.slice[i%3] + st.ptr.id
	}
	// Verify every register-promoted / spilled object survived intact after the loop!
	if head.id != 200 || head.nums[0] != 55 || head.nums[1] != 66 {
		panic(fmt.Sprintf("Wave2A head corrupted: id=%d nums=%v", head.id, head.nums))
	}
	if iface.AddVal(5) != 260 {
		panic(fmt.Sprintf("Wave2A iface corrupted: got=%d want 260", iface.AddVal(5)))
	}
	nb, ok := anyVal.(*wave2ABox)
	if !ok || nb.id != 200 || nb.nums[1] != 66 {
		panic("Wave2A anyVal corrupted after cold GC")
	}
	if st.tag != 9 || st.ptr.id != 100 || st.slice[2] != 303 || st.label != fmt.Sprintf("w2a-%d", n) {
		panic(fmt.Sprintf("Wave2A struct-with-ptrs corrupted: %+v", st))
	}
	if nested[0][2] != 7 || nested[1][2] != 17 || vals[len(vals)-1] != trigger1+900 {
		panic("Wave2A nested/mutated slices corrupted after cold GC")
	}
	return acc + len(vals)
}

//go:noinline
func wave2AAcyclicScopedPushPop(x *wave2ABox, doGC bool) int {
	// Acyclic cold-GC function -> exercises `ScopedPushPop` (zero bb0 push, zero fast-path pop!)
	if doGC {
		_ = wave2AChurnAndGC(25)
	}
	return x.id + x.nums[0] + x.nums[1]
}

//go:noinline
func wave2ADeadRootReclamation() (int, uint64, uint64) {
	// Keep one register-promoted slice live while a dead transient chain becomes unreachable
	// BEFORE explicit `runtime.GC()` inside the SAME function (zero false retention!).
	keep := []int{41, 42, 43}
	var head *wave2ABox
	for i := 0; i < 400; i++ {
		head = &wave2ABox{id: i, nums: make([]int, 16), next: head}
	}
	var peak runtime.MemStats
	runtime.ReadMemStats(&peak)
	sumDead := head.id + head.next.id
	// `head` is dead after this point; `keep` remains live!
	runtime.GC()
	runtime.GC()
	var after runtime.MemStats
	runtime.ReadMemStats(&after)
	if keep[0] != 41 || keep[1] != 42 || keep[2] != 43 {
		panic("Wave2A live slice corrupted during dead-root reclamation")
	}
	return sumDead + keep[0] + keep[1] + keep[2], peak.HeapObjects, after.HeapObjects
}

func testWave2AGcShrinkWrapTorture() {
	// 1. Hot loop + cold GC branch (`LazyPush`) with register-promoted pointers/slices/nested/ifaces/structs
	rCold := wave2ALoopWithColdGC(200, 17, 131, -1)
	rCold2 := wave2ALoopWithColdGC(200, 17, 131, -1)
	if rCold != rCold2 || rCold <= 0 {
		panic(fmt.Sprintf("Wave2A loop cold-GC mismatch: %d vs %d", rCold, rCold2))
	}
	// 2. Fast-path early return before any cold GC runs (must not leak/corrupt shadow stack!)
	rFast := wave2ALoopWithColdGC(200, 17, 131, 10)
	if rFast <= 0 {
		panic(fmt.Sprintf("Wave2A loop fast-path FAIL: %d", rFast))
	}
	// 3. Acyclic `ScopedPushPop` fast-path + cold-GC stress
	box := &wave2ABox{id: 77, nums: []int{10, 20}}
	for i := 0; i < 2000; i++ {
		got := wave2AAcyclicScopedPushPop(box, (i&255) == 127)
		if got != 107 {
			panic(fmt.Sprintf("Wave2A ScopedPushPop FAIL at %d: got=%d want 107", i, got))
		}
	}
	// 4. Exact dead-root reclamation (zero false retention after active safepoint!)
	tot, peakObjs, afterObjs := wave2ADeadRootReclamation()
	if tot != (399+398+41+42+43) {
		panic(fmt.Sprintf("Wave2A dead-root sum FAIL: got=%d", tot))
	}
	if afterObjs+200 >= peakObjs {
		panic(fmt.Sprintf("Wave2A dead-root false retention: peak=%d after=%d", peakObjs, afterObjs))
	}
	fmt.Println("Wave2A OK")
}

func main() {
	testP01InteriorPtrs()
	testP02SliceEscape()
	testP03ParenBCE()
	testP04DeferAndPanicRoots()
	testP05PtrKeyMap()
	testP1Regressions()
	testR3Regressions()
	testWave1Soundness()
	testWave2AGcShrinkWrapTorture()
	fmt.Println("ALL M11 SOUNDNESS REGRESSIONS PASSED")
}
