package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/bits"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"syscall"
	tm "time"
	u "unsafe"
)

// File A imports stdlib `encoding/binary` while File B (`wasm_helper.go`) imports
// `m12e2e/internal/binary` — both named `binary` in different files of `package main`!
func readBE32(b []byte) uint32 {
	return binary.BigEndian.Uint32(b)
}

// 3-level promoted-method shadowing test (Go Spec §Selectors: depth 1 shadows depth 2)
type deepBackend struct{ calls int }

func (d *deepBackend) Run() int {
	d.calls += 100
	return d.calls
}

type midBackend struct {
	deepBackend
	batches int
}

func (m *midBackend) Run() int {
	m.batches++
	return m.batches
}

type outerBackend struct {
	midBackend
	interrupts int
}

func (o *outerBackend) Interrupt() { o.interrupts++ }

type runnerIface interface {
	Run() int
}

// Fix #8: `S { Deep { A }; B }` must pick B.M (depth 1) over Deep.A.M (depth 2),
// and `Outer { Mid { TagA }; TagA }` must dispatch through Outer.TagA (depth 1), NOT Outer.Mid.TagA (depth 2)!
type depthA struct{ tag int }

func (a *depthA) M() int    { return 200 }
func (a *depthA) Tag() int  { return a.tag }

type depthDeep struct{ depthA }

type depthB struct{}

func (b *depthB) M() int { return 100 }

type depthS struct {
	depthDeep
	depthB
}

type depthMid struct{ depthA }

type depthOuter struct {
	depthMid
	depthA
}

type mCaller interface{ M() int }
type tagCaller interface{ Tag() int }

// Fix #9: Recursive generic array layout (`A[T]` instantiated before `B[T]`)
type recArr[T any] [1]*recNode[T]
type recNode[T any] struct {
	X recArr[T]
	Y int64
}

// R3 #12: Non-generic placeholder referencing recursive generic struct
type nonGenArr [1]*genRecNode[int]
type genRecNode[T any] struct {
	X nonGenArr
	Y int64
}

// R3 #2: Concrete non-interface error & unrelated multi-field struct error (must NOT deref / duck-type)
type myIntErr int

func (e myIntErr) Error() string { return "file does not exist" }

type fakePathErr struct {
	a, b, c int
}

func (e fakePathErr) Error() string { return "fake path err" }

// R3 #5: Unexported vs exported struct field settability (+ R4 #9 RO bits)
type privFieldStruct struct {
	secret int
	Public int
	privSl []int
}

type embUnexpInner struct {
	Exp  int
	priv int
}

type embUnexpOuter struct {
	embUnexpInner
}

// R4 #10: Wrong-signature method (`M() string` vs `mCaller.M() int`)
type wrongSigM struct{}

func (wrongSigM) M() string { return "wrong" }

// R4 #11: Bare user `PathError` MUST NOT be unwrapped by `os.IsNotExist`
type PathError struct {
	Op   string
	Path string
	Err  error
}

func (e *PathError) Error() string { return e.Op + " " + e.Path }

// R4 #12: Depth-2 embedded interface beats depth-3 concrete promoted method
type midWithIface struct {
	depthIfaceM
}

type deepConcreteWrap struct {
	depthMid
}

type outerDepth2Iface struct {
	deepConcreteWrap
	midWithIface
}

type deferBumpIface interface {
	Bump()
}

type deferBumpImpl struct{ n *int }

func (b deferBumpImpl) Bump() { *b.n++ }

type deferBumpWrap struct {
	deferBumpIface
}

// R4 #12: Defined-type placeholder layout propagation (`type defArr [1][]defNode; type defAliasArr defArr`)
type defArr [1][]defNode
type defAliasArr defArr
type defNode struct {
	X defAliasArr
	Y int64
}

// R4 #12: Top-level inferred typed constant (`const r4HighU64 = uint64(1) << 63`)
const r4HighU64 = uint64(1) << 63

// R4 #3/#5 helpers
func freshHeapInt(v int) *int {
	p := new(int)
	*p = v
	return p
}

func consumePtrPair(p *int, _ int) bool {
	return *p == 77
}

func switchCaseGCNoLocals() bool {
	switch {
	case consumePtrPair(freshHeapInt(77), forceGCInt(1)):
		return true
	}
	return false
}

// R3 #6: Defined string key type & composite key containing interface field
type myStrKey string

type ifaceFieldKey struct {
	X any
}

// R3 #11: Embedded interface at depth 1 MUST beat concrete promoted method at depth 2
type depthIfaceM interface {
	M() int
}

type implDepthIfaceM struct{}

func (implDepthIfaceM) M() int { return 333 }

type outerWithDepthIface struct {
	depthMid
	depthIfaceM
}

// R3 #3a: Array slice aliasing & non-dangling return
func sliceArrMut(a *[4]int) []int {
	return (*a)[:3:4]
}

// R3 #3b: Function with ZERO GC-bearing locals/params/results slicing temp across GC
func forceGCInt(ret int) int {
	for k := 0; k < 200; k++ {
		junk := make([]byte, 64)
		junk[0] = byte(k)
		_ = junk
	}
	runtime.GC()
	for k := 0; k < 200; k++ {
		junk := make([]byte, 64)
		junk[0] = 0xAA
		_ = junk
	}
	return ret
}

func mkSlice99() []int {
	s := make([]int, 8)
	s[0] = 99
	return s
}

func noLocalsSliceGC() int {
	return mkSlice99()[:8:forceGCInt(8)][0]
}

func newNonPtrArr() *[8]byte {
	a := new([8]byte)
	for i := 0; i < 8; i++ {
		a[i] = byte(i + 1)
	}
	return a
}

// R3 #13: Local parameter named `unsafe` must NOT shadow aliased `u "unsafe"`
func shadowedUnsafeParam(unsafe int) uintptr {
	return u.Sizeof(unsafe)
}

func mustPanic(name string, fn func()) {
	panicked := false
	func() {
		defer func() {
			if recover() != nil {
				panicked = true
			}
		}()
		fn()
	}()
	if !panicked {
		panic("expected panic in " + name)
	}
}

func testThreeIndexSlice() {
	base := []int{10, 20, 30, 40, 50}
	sub := base[1:3:3]
	if len(sub) != 2 || cap(sub) != 2 || sub[0] != 20 || sub[1] != 30 {
		panic("3-index slice mismatch")
	}
	grown := append(sub, 99)
	if base[3] != 40 || grown[2] != 99 {
		panic("3-index slice aliased parent backing array")
	}
}

func testSingleEvalIndexAssign() {
	arr := [3]int{1, 2, 3}
	calls := 0
	getArr := func() *[3]int {
		calls++
		return &arr
	}
	getArr()[1] = 77
	if calls != 1 || arr[1] != 77 {
		panic(fmt.Sprintf("index lhs evaluated %d times, val=%d", calls, arr[1]))
	}
	// Fix #12: single evaluation on slice/array ++/--/+= AND map ++/+=
	sl := []int{10, 20, 30}
	sCalls, iCalls := 0, 0
	getSl := func() []int {
		sCalls++
		return sl
	}
	getIdx := func() int {
		iCalls++
		return 1
	}
	getSl()[getIdx()]++
	if sCalls != 1 || iCalls != 1 || sl[1] != 21 {
		panic(fmt.Sprintf("slice++ evals=(%d,%d) val=%d", sCalls, iCalls, sl[1]))
	}
	getSl()[getIdx()] += 5
	if sCalls != 2 || iCalls != 2 || sl[1] != 26 {
		panic(fmt.Sprintf("slice+= evals=(%d,%d) val=%d", sCalls, iCalls, sl[1]))
	}
	mp := map[string]int{"k": 10}
	mCalls, kCalls := 0, 0
	getMp := func() map[string]int {
		mCalls++
		return mp
	}
	getKey := func() string {
		kCalls++
		return "k"
	}
	getMp()[getKey()]++
	if mCalls != 1 || kCalls != 1 || mp["k"] != 11 {
		panic(fmt.Sprintf("map++ evals=(%d,%d) val=%d", mCalls, kCalls, mp["k"]))
	}
	getMp()[getKey()] += 7
	if mCalls != 2 || kCalls != 2 || mp["k"] != 18 {
		panic(fmt.Sprintf("map+= evals=(%d,%d) val=%d", mCalls, kCalls, mp["k"]))
	}
}

func testThreeIndexSliceGcRooting() {
	forceGC := func() int {
		for k := 0; k < 200; k++ {
			junk := make([]byte, 64)
			junk[0] = byte(k)
			_ = junk
		}
		runtime.GC()
		for k := 0; k < 200; k++ {
			junk := make([]byte, 64)
			junk[0] = 0xAA
			_ = junk
		}
		return 8
	}
	mkBuf := func() []byte {
		b := make([]byte, 8)
		for i := range b {
			b[i] = byte(i + 1)
		}
		return b
	}
	sum := 0
	for _, v := range mkBuf()[:8:forceGC()] {
		sum += int(v)
	}
	if sum != 36 {
		panic(fmt.Sprintf("3-index slice GC UAF: sum=%d want 36", sum))
	}
}

func testRangeGcRooting() {
	var seen []string
	for _, item := range []string{"interpreter", "native", "verified"} {
		seen = append(seen, item)
		for k := 0; k < 150; k++ {
			b := make([]byte, 32)
			b[0] = byte(k)
			_ = b
		}
		runtime.GC()
		for k := 0; k < 150; k++ {
			b := make([]byte, 32)
			_ = b
		}
	}
	if strings.Join(seen, ",") != "interpreter,native,verified" {
		panic("range iterable swept by GC: " + strings.Join(seen, ","))
	}
}

func testUnsignedConstFoldAndDivMagic() {
	d := uint32(3)
	s := uint32(bits.Len32(d) - 1)
	twoPow := uint64(1) << (32 + s)
	m := (twoPow + uint64(d) - 1) / uint64(d)
	xa := ((uint64(1)<<32)/uint64(d))*uint64(d) - 1
	if (xa*m)>>(32+s) != xa/uint64(d) {
		panic("uint64(1)<<32 typed constant lost unsignedness")
	}
	// Fix #13: parenthesized unsigned constant shifts stay uint64
	u64Hi := (1 + uint64(0)) << 63
	if u64Hi>>63 != 1 {
		panic(fmt.Sprintf("parenthesized uint64 shift lost unsignedness: %d", u64Hi>>63))
	}
	u64Hi2 := (uint64(1) + 0) << 63
	if u64Hi2>>63 != 1 {
		panic(fmt.Sprintf("parenthesized uint64 shift2 failed: %d", u64Hi2>>63))
	}
}

func testReflectAndJsonAndLargeFile() {
	// 1. reflect.Value.Bytes on [32]byte via fmt.Sprintf("%x", sha256.Sum256(...))
	sum := sha256.Sum256([]byte("gantry-m12"))
	gotHex := fmt.Sprintf("%x", sum)
	wantHex := fmt.Sprintf("%x", sum[:])
	if gotHex != wantHex || len(gotHex) != 64 {
		panic("array %x mismatch: " + gotHex)
	}

	// 2. reflect.Value.{SetZero, UnsafeAddr, Clear, SetMapIndex} + P0 safety checks (#1, #2)
	mustPanic("SetZero(scalar)", func() {
		reflect.ValueOf(42).SetZero()
	})
	mustPanic("SetZero(struct)", func() {
		type pair struct{ a, b int }
		reflect.ValueOf(pair{1, 2}).SetZero()
	})
	v := 42
	rv := reflect.ValueOf(&v).Elem()
	if rv.UnsafeAddr() == 0 {
		panic("UnsafeAddr returned 0")
	}
	rv.SetZero()
	if v != 0 {
		panic("SetZero failed")
	}
	mp := map[string]int{"a": 1, "b": 2}
	rm := reflect.ValueOf(mp)
	rm.SetMapIndex(reflect.ValueOf("c"), reflect.ValueOf(3))
	if mp["c"] != 3 {
		panic("SetMapIndex insert failed")
	}
	// Fix #2a: mismatched value type (int into map[int][32]byte) MUST panic cleanly (no OOB read!)
	bigMap := map[int][32]byte{}
	mustPanic("SetMapIndex(type-mismatch)", func() {
		reflect.ValueOf(bigMap).SetMapIndex(reflect.ValueOf(1), reflect.ValueOf(99))
	})
	// Fix #2b: boxing concrete scalar into map[string]any
	anyMap := map[string]any{}
	reflect.ValueOf(anyMap).SetMapIndex(reflect.ValueOf("answer"), reflect.ValueOf(42))
	if got, ok := anyMap["answer"].(int); !ok || got != 42 {
		panic(fmt.Sprintf("SetMapIndex interface boxing failed: %v (%T)", anyMap["answer"], anyMap["answer"]))
	}
	// Fix #2c: composite struct keys & interface keys without 0-len key collision
	type compKey struct {
		A int
		B string
	}
	ckMap := map[compKey]int{}
	rck := reflect.ValueOf(ckMap)
	rck.SetMapIndex(reflect.ValueOf(compKey{1, "x"}), reflect.ValueOf(101))
	rck.SetMapIndex(reflect.ValueOf(compKey{2, "y"}), reflect.ValueOf(202))
	if len(ckMap) != 2 || ckMap[compKey{1, "x"}] != 101 || ckMap[compKey{2, "y"}] != 202 {
		panic(fmt.Sprintf("SetMapIndex composite key collision: len=%d", len(ckMap)))
	}
	ikMap := map[any]int{}
	rik := reflect.ValueOf(ikMap)
	rik.SetMapIndex(reflect.ValueOf(10), reflect.ValueOf(1000))
	rik.SetMapIndex(reflect.ValueOf("ten"), reflect.ValueOf(2000))
	if len(ikMap) != 2 || ikMap[10] != 1000 || ikMap["ten"] != 2000 {
		panic(fmt.Sprintf("SetMapIndex interface key collision: len=%d", len(ikMap)))
	}
	rm.Clear()
	if len(mp) != 0 {
		panic("Clear failed")
	}

	// 3. RFC 8259 JSON UTF-16 surrogate pair decoding & error.Error() dispatch
	var obj struct {
		Emoji string `json:"emoji"`
	}
	if err := json.Unmarshal([]byte(`{"emoji":"\uD83D\uDE00"}`), &obj); err != nil {
		panic("surrogate json failed: " + err.Error())
	}
	if obj.Emoji != "\U0001F600" {
		panic("surrogate pair decode mismatch")
	}
	if err := json.Unmarshal([]byte(`{invalid`), &obj); err == nil || len(err.Error()) == 0 {
		panic("expected valid error.Error() on bad json")
	}

	// 4. Growable os.ReadFile (> 64 KiB) + os.Stat + filepath.Base + (*os.File).ReadAt
	dir, err := os.MkdirTemp("", "gantry_m12_")
	if err != nil {
		panic(err.Error())
	}
	defer os.RemoveAll(dir)
	bigPath := filepath.Join(dir, "big_100k.bin")
	defer os.Remove(bigPath)
	big := make([]byte, 100*1024)
	for i := range big {
		big[i] = byte((i * 31) & 0xff)
	}
	if err := os.WriteFile(bigPath, big, 0o644); err != nil {
		panic(err.Error())
	}
	fi, err := os.Stat(bigPath)
	if err != nil || fi.IsDir() || fi.Size() != int64(len(big)) || fi.Name() != "big_100k.bin" {
		panic("os.Stat mismatch")
	}
	if filepath.Base(bigPath) != "big_100k.bin" {
		panic("filepath.Base mismatch")
	}
	readBack, err := os.ReadFile(bigPath)
	if err != nil || len(readBack) != len(big) || readBack[99999] != big[99999] {
		panic(fmt.Sprintf("os.ReadFile >64KiB failed: len=%d", len(readBack)))
	}
	// Fix #4: spare capacity b[len:cap] MUST be zero-initialized (no stale heap leakage!)
	if cap(readBack) > len(readBack) {
		spare := readBack[len(readBack):cap(readBack)]
		for i := 0; i < len(spare) && i < 256; i++ {
			if spare[i] != 0 {
				panic(fmt.Sprintf("os.ReadFile spare byte[%d]=%d != 0", i, spare[i]))
			}
		}
	}
	// Fix #5: File.ReadAt MUST NOT clobber sequential Read offset!
	f, err := os.Open(bigPath)
	if err != nil {
		panic(err.Error())
	}
	var head1, chunk, head2 [4]byte
	if n, err := f.Read(head1[:]); err != nil || n != 4 || head1[0] != big[0] || head1[3] != big[3] {
		panic("File.Read head1 mismatch")
	}
	if n, err := f.ReadAt(chunk[:], 70000); err != nil || n != 4 || chunk[0] != big[70000] {
		panic("File.ReadAt mismatch")
	}
	if n, err := f.Read(head2[:]); err != nil || n != 4 || head2[0] != big[4] || head2[3] != big[7] {
		panic(fmt.Sprintf("File.ReadAt clobbered Read offset: got %v want %v", head2, big[4:8]))
	}
	_ = f.Close()
	// Fix #5: os.IsNotExist / os.IsExist null-safety + real error classification
	if os.IsNotExist(nil) || os.IsExist(nil) {
		panic("IsNotExist/IsExist(nil) must be false")
	}
	if os.IsNotExist(errors.New("unrelated error")) || os.IsExist(errors.New("unrelated error")) {
		panic("IsNotExist/IsExist(unrelated) must be false")
	}
	if err := os.Mkdir(dir, 0o755); err == nil || !os.IsExist(err) || os.IsNotExist(err) {
		panic("os.Mkdir(existing) must satisfy os.IsExist(err)")
	}
	if _, err := os.Stat(filepath.Join(dir, "missing.bin")); err == nil || !os.IsNotExist(err) || os.IsExist(err) || len(err.Error()) == 0 {
		panic("missing os.Stat error mismatch")
	}
	if fiDir, err := os.Stat(dir); err != nil || !fiDir.IsDir() {
		panic("os.Stat(dir) IsDir mismatch")
	}
	if fiL, err := os.Lstat(bigPath); err != nil || fiL.IsDir() || fiL.Size() != int64(len(big)) {
		panic("os.Lstat(file) mismatch")
	}
}

func testConcurrentRandAndM12R2() {
	// Fix #6: Concurrent `math/rand` (`runtime.rand` atomic CAS)
	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			acc := 0
			for i := 0; i < 64; i++ {
				acc += rand.Intn(100)
			}
			_ = acc
		}()
	}
	wg.Wait()

	// Fix #8: Shallowest-depth promoted method dispatch (`S { Deep { A }; B }` and `Outer { Mid { A }; A }`)
	s := &depthS{}
	var mc mCaller = s
	if s.M() != 100 || mc.M() != 100 {
		panic(fmt.Sprintf("depth-1 B.M failed to beat depth-2 Deep.A.M: direct=%d iface=%d", s.M(), mc.M()))
	}
	out := &depthOuter{
		depthMid: depthMid{depthA: depthA{tag: 11}},
		depthA:   depthA{tag: 22},
	}
	var tc tagCaller = out
	if out.Tag() != 22 || tc.Tag() != 22 {
		panic(fmt.Sprintf("Outer.Tag dispatched through Mid.A instead of Outer.A: direct=%d iface=%d", out.Tag(), tc.Tag()))
	}

	// Fix #9: Recursive generic array layout (`recArr[int]` instantiated before `recNode[int]`)
	var root recArr[int]
	node := recNode[int]{Y: 0x12345678}
	node.X[0] = &node
	root[0] = &node
	if u.Offsetof(node.Y) != 8 || root[0].Y != 0x12345678 || root[0].X[0] != &node {
		panic(fmt.Sprintf("recursive generic array layout corrupted: off=%d Y=%x", u.Offsetof(node.Y), root[0].Y))
	}

	// Fix #10: Per-file builtin `unsafe` aliases (`u` in main.go, `v` in wasm_helper.go)
	val64 := int64(7)
	if u.Sizeof(val64) != 8 || helperUnsafePtrSize(&val64) != 8 {
		panic("per-file unsafe aliases failed")
	}
}

func testComplexSmithDiv() {
	q := complex(1, 2) / complex(math.Inf(1), math.NaN())
	if real(q) != 0 || imag(q) != 0 {
		panic("complex Inf/NaN division failed")
	}
	q2 := complex(1, 0) / complex(math.MaxFloat64, math.MaxFloat64)
	if math.IsNaN(real(q2)) || math.IsNaN(imag(q2)) {
		panic("complex max-float division overflowed")
	}
}

func testM12R3Regressions() {
	// R3 P0 #1: reflect.Value.Index bounds check (slice, array, string)
	mustPanic("Index(slice-oob-hi)", func() {
		reflect.ValueOf([]int{1, 2}).Index(2)
	})
	mustPanic("Index(slice-oob-neg)", func() {
		reflect.ValueOf([]int{1, 2}).Index(-1)
	})
	mustPanic("Index(array-oob)", func() {
		arr := [2]int{1, 2}
		reflect.ValueOf(&arr).Elem().Index(2)
	})
	mustPanic("Index(string-oob)", func() {
		reflect.ValueOf("ab").Index(2)
	})
	slIdx := []int{10, 20}
	reflect.ValueOf(&slIdx).Elem().Index(1).SetZero()
	if slIdx[0] != 10 || slIdx[1] != 0 {
		panic("valid reflect Index.SetZero failed")
	}

	// R3 P0 #2: os.IsNotExist / os.IsExist concrete error, no duck-typing, Errno, sentinels, os.Open
	if os.IsNotExist(myIntErr(1)) || os.IsExist(myIntErr(1)) {
		panic("concrete scalar myIntErr(1) misclassified")
	}
	if os.IsNotExist(fakePathErr{1, 2, 3}) || os.IsExist(fakePathErr{1, 2, 3}) {
		panic("unrelated fakePathErr struct misclassified")
	}
	if os.IsNotExist(errors.New("item does not exist")) || os.IsExist(errors.New("item already exists")) {
		panic("substring error text misclassified")
	}
	if !os.IsNotExist(os.ErrNotExist) || os.IsExist(os.ErrNotExist) {
		panic("os.ErrNotExist misclassified")
	}
	if !os.IsExist(os.ErrExist) || os.IsNotExist(os.ErrExist) {
		panic("os.ErrExist misclassified")
	}
	if !os.IsNotExist(syscall.ENOENT) || os.IsExist(syscall.ENOENT) {
		panic("syscall.ENOENT misclassified")
	}
	if !os.IsExist(syscall.EEXIST) || os.IsNotExist(syscall.EEXIST) {
		panic("syscall.EEXIST misclassified")
	}
	if _, err := os.Open("/nonexistent_gantry_r3_missing_file_xyz"); err == nil || !os.IsNotExist(err) || os.IsExist(err) {
		panic("os.Open missing file must satisfy os.IsNotExist(err)")
	}

	// R3 P0 #3: Array slice aliasing + non-dangling return + zero-locals GC frame + non-ptr-elem *[8]byte
	arr4 := [4]int{1, 2, 3, 4}
	slMut := sliceArrMut(&arr4)
	slMut[0] = 777
	runtime.GC()
	if arr4[0] != 777 || slMut[2] != 3 {
		panic(fmt.Sprintf("array slice aliasing broken: arr4[0]=%d slMut[2]=%d", arr4[0], slMut[2]))
	}
	if got := noLocalsSliceGC(); got != 99 {
		panic(fmt.Sprintf("noLocalsSliceGC got %d want 99", got))
	}
	arrBytes := (*newNonPtrArr())[:forceGCInt(8)]
	bSum := 0
	for _, b := range arrBytes {
		bSum += int(b)
	}
	if bSum != 36 {
		panic(fmt.Sprintf("(*new([8]byte))[:forceGC()] swept: sum=%d want 36", bSum))
	}

	// R3 P0 #4: Unrooted temp base across index++ AND lexical eval order `base()[idx()] += rhs()`
	make([]int, 1)[forceGCInt(0)]++
	var order []string
	ordSlice := []int{10, 20}
	getBase := func() []int {
		order = append(order, "base")
		return ordSlice
	}
	getI := func() int {
		order = append(order, "idx")
		return 1
	}
	getRhs := func() int {
		order = append(order, "rhs")
		return 5
	}
	getBase()[getI()] += getRhs()
	if strings.Join(order, ",") != "base,idx,rhs" || ordSlice[1] != 25 {
		panic(fmt.Sprintf("compound assign order=%v val=%d", order, ordSlice[1]))
	}
	var morder []string
	ordMap := map[string]int{"k": 10}
	getMBase := func() map[string]int {
		morder = append(morder, "mbase")
		return ordMap
	}
	getMKey := func() string {
		morder = append(morder, "mkey")
		return "k"
	}
	getMRhs := func() int {
		morder = append(morder, "mrhs")
		return 7
	}
	getMBase()[getMKey()] += getMRhs()
	if strings.Join(morder, ",") != "mbase,mkey,mrhs" || ordMap["k"] != 17 {
		panic(fmt.Sprintf("map compound assign order=%v val=%d", morder, ordMap["k"]))
	}

	// R3 P1 #5: Unexported struct field CanSet == false & SetZero panics
	ps := privFieldStruct{secret: 7, Public: 9}
	rps := reflect.ValueOf(&ps).Elem()
	if rps.Field(0).CanSet() {
		panic("unexported field must not be settable")
	}
	mustPanic("SetZero(unexported-field)", func() {
		rps.Field(0).SetZero()
	})
	if !rps.Field(1).CanSet() {
		panic("exported field must be settable")
	}
	rps.Field(1).SetZero()
	if ps.secret != 7 || ps.Public != 0 {
		panic("unexported/exported SetZero corrupted struct")
	}

	// R3 P1 #6: reflect map parity (interface impl, bad key panic, nil map delete no-op, MyStr key, unhashable iface field)
	errMap := map[int]error{}
	mustPanic("SetMapIndex(int-into-error)", func() {
		reflect.ValueOf(errMap).SetMapIndex(reflect.ValueOf(1), reflect.ValueOf(42))
	})
	reflect.ValueOf(errMap).SetMapIndex(reflect.ValueOf(1), reflect.ValueOf(errors.New("boom")))
	if errMap[1] == nil || errMap[1].Error() != "boom" {
		panic("SetMapIndex(error) failed")
	}
	mustPanic("MapIndex(bad-key-type)", func() {
		reflect.ValueOf(map[string]int{"a": 1}).MapIndex(reflect.ValueOf(123))
	})
	var nilMap map[string]int
	reflect.ValueOf(nilMap).SetMapIndex(reflect.ValueOf("k"), reflect.Value{})
	mustPanic("SetMapIndex(nil-map-insert)", func() {
		reflect.ValueOf(nilMap).SetMapIndex(reflect.ValueOf("k"), reflect.ValueOf(1))
	})
	msMap := map[myStrKey]int{"hi": 11}
	rms := reflect.ValueOf(msMap)
	if rms.MapIndex(reflect.ValueOf(myStrKey("hi"))).Int() != 11 {
		panic("reflect MapIndex on defined string key failed")
	}
	rms.SetMapIndex(reflect.ValueOf(myStrKey("bye")), reflect.ValueOf(22))
	if msMap[myStrKey("bye")] != 22 {
		panic("reflect SetMapIndex on defined string key failed")
	}
	msSum := 0
	for k, v := range msMap {
		if k == "hi" || k == "bye" {
			msSum += v
		}
	}
	if msSum != 33 {
		panic(fmt.Sprintf("for-range on map[myStrKey]int sum=%d want 33", msSum))
	}
	mustPanic("SetMapIndex(unhashable-iface-field)", func() {
		ukMap := map[ifaceFieldKey]int{}
		reflect.ValueOf(ukMap).SetMapIndex(reflect.ValueOf(ifaceFieldKey{X: []int{1}}), reflect.ValueOf(1))
	})

	// R3 P1 #11: Embedded interface at depth 1 beats concrete promoted method at depth 2
	oi := outerWithDepthIface{depthIfaceM: implDepthIfaceM{}}
	var mcI mCaller = oi
	if oi.M() != 333 || mcI.M() != 333 {
		panic(fmt.Sprintf("embedded depth-1 iface failed to beat depth-2 concrete: direct=%d iface=%d", oi.M(), mcI.M()))
	}

	// R3 P1 #12: Non-generic placeholder referencing recursive generic struct
	gn := genRecNode[int]{Y: 0x55AA}
	gn.X[0] = &gn
	if u.Offsetof(gn.Y) != 8 || gn.X[0].Y != 0x55AA {
		panic(fmt.Sprintf("non-generic recursive layout broken: off=%d Y=%x", u.Offsetof(gn.Y), gn.X[0].Y))
	}

	// R3 P1 #13: Aliased builtin `unsafe` unshadowed by local parameter named `unsafe`
	if shadowedUnsafeParam(42) != 8 || helperShadowedUnsafe(42) != 8 {
		panic("shadowed unsafe parameter broke aliased unsafe import")
	}

	// R3 P1 #14: Runtime variable right shift on folded unsigned constant `uint64(1)<<63`
	shiftN := uint(63)
	if (uint64(1)<<63)>>shiftN != 1 {
		panic("folded uint64(1)<<63 lost unsignedness on variable right shift")
	}

	// === R4 Regressions ===
	// R4 #3: Zero-local switch case expression GC frame
	if !switchCaseGCNoLocals() {
		panic("switchCaseGCNoLocals swept temp ptr")
	}

	// R4 #4: Slice header snapshot across mutating/GC bounds `getSnapSrc()[replace():clearAndGC()]`
	snapSrc := []byte{10, 20, 30, 40, 50, 60}
	getSnapSrc := func() []byte { return snapSrc }
	replaceS := func() int {
		snapSrc = []byte{99, 99}
		return 1
	}
	clearAndGCS := func() int {
		snapSrc = nil
		return forceGCInt(5)
	}
	snapSub := getSnapSrc()[replaceS():clearAndGCS()]
	if len(snapSub) != 4 || snapSub[0] != 20 || snapSub[3] != 50 {
		panic(fmt.Sprintf("slice header snapshot failed: len=%d vals=%v", len(snapSub), snapSub))
	}

	// R4 #5: Temporary stack-backed array with GC pointer elems
	if *[1]*int{freshHeapInt(55)}[forceGCInt(0)] != 55 {
		panic("temp stack array pointer element swept by GC")
	}

	// R4 #6: Comma-ok map lookup roots temporary map across GC key evaluation
	mkTmpMap := func() map[string]int {
		return map[string]int{"ok": 88}
	}
	gcKey := func() string {
		_ = forceGCInt(0)
		return "ok"
	}
	if mv, ok := mkTmpMap()[gcKey()]; !ok || mv != 88 {
		panic(fmt.Sprintf("comma-ok temp map swept: mv=%d ok=%v", mv, ok))
	}

	// R4 #7: Compound shift RHS does NOT inherit narrow LHS type (`u8 >>= 256 >> n`)
	u8v := uint8(16)
	sh7 := uint(7)
	u8v >>= 256 >> sh7
	if u8v != 4 {
		panic(fmt.Sprintf("u8 >>= 256 >> 7 = %d, want 4", u8v))
	}
	u8sl := []uint8{32}
	u8sl[0] >>= 256 >> sh7
	if u8sl[0] != 8 {
		panic(fmt.Sprintf("u8sl[0] >>= 256 >> 7 = %d, want 8", u8sl[0]))
	}
	u8mp := map[int]uint8{0: 64}
	u8mp[0] >>= 256 >> sh7
	if u8mp[0] != 16 {
		panic(fmt.Sprintf("u8mp[0] >>= 256 >> 7 = %d, want 16", u8mp[0]))
	}

	// R4 #8: Closed-file Write returns error matching `errors.Is(err, os.ErrClosed)`
	clDir, clErr := os.MkdirTemp("", "gantry_r4_cl_")
	if clErr != nil {
		panic(clErr.Error())
	}
	defer os.RemoveAll(clDir)
	clPath := filepath.Join(clDir, "closed.txt")
	clF, clErr := os.Create(clPath)
	if clErr != nil {
		panic(clErr.Error())
	}
	_ = clF.Close()
	if _, wErr := clF.Write([]byte("x")); !errors.Is(wErr, os.ErrClosed) {
		panic(fmt.Sprintf("closed file Write err=%v, want errors.Is(os.ErrClosed)", wErr))
	}

	// R4 #9: Reflect STICKY_RO vs EMBED_RO
	psSl := privFieldStruct{secret: 1, Public: 2, privSl: []int{11, 22}}
	rpsSl := reflect.ValueOf(&psSl).Elem()
	if rpsSl.Field(2).Index(0).CanSet() {
		panic("element of unexported slice field must not be settable")
	}
	mustPanic("SetZero(unexported-slice-elem)", func() {
		rpsSl.Field(2).Index(0).SetZero()
	})
	eo := embUnexpOuter{embUnexpInner: embUnexpInner{Exp: 44, priv: 55}}
	reo := reflect.ValueOf(&eo).Elem()
	if reo.Field(0).CanSet() {
		panic("unexported embedded struct itself must not be settable")
	}
	if !reo.Field(0).Field(0).CanSet() {
		panic("exported field inside unexported embedded struct must be settable")
	}
	reo.Field(0).Field(0).SetZero()
	if eo.Exp != 0 || eo.priv != 55 {
		panic("SetZero on exported field of unexported embedded struct failed")
	}
	if reo.Field(0).Field(1).CanSet() {
		panic("unexported field inside unexported embedded struct must not be settable")
	}

	// R4 #10: Static interface assignability, signature matching, exact composite element identity
	mcMap := map[int]mCaller{}
	var nilAny any
	mustPanic("SetMapIndex(nil-any-into-mCaller)", func() {
		reflect.ValueOf(mcMap).SetMapIndex(reflect.ValueOf(1), reflect.ValueOf(&nilAny).Elem())
	})
	mustPanic("SetMapIndex(wrong-sig-M-into-mCaller)", func() {
		reflect.ValueOf(mcMap).SetMapIndex(reflect.ValueOf(1), reflect.ValueOf(wrongSigM{}))
	})
	arrStrMap := map[[1]string]int{[1]string{"a"}: 1}
	mustPanic("MapIndex([1]myStrKey-into-[1]string)", func() {
		reflect.ValueOf(arrStrMap).MapIndex(reflect.ValueOf([1]myStrKey{"a"}))
	})
	mustPanic("SetMapIndex([1]myStrKey-into-[1]string)", func() {
		reflect.ValueOf(arrStrMap).SetMapIndex(reflect.ValueOf([1]myStrKey{"a"}), reflect.ValueOf(2))
	})

	// R4 #11: Exact os.IsNotExist / os.IsExist rules
	if os.IsNotExist(errors.New("file does not exist")) {
		panic("os.IsNotExist must NOT match arbitrary errors.New text")
	}
	if os.IsNotExist(fmt.Errorf("wrap: %w", os.ErrNotExist)) {
		panic("os.IsNotExist must NOT unwrap fmt.Errorf")
	}
	if os.IsNotExist(&PathError{Op: "open", Path: "x", Err: os.ErrNotExist}) {
		panic("os.IsNotExist must NOT unwrap bare user PathError")
	}
	if !os.IsNotExist(&os.PathError{Op: "open", Path: "x", Err: os.ErrNotExist}) {
		panic("os.IsNotExist must unwrap real *os.PathError")
	}
	if !os.IsExist(syscall.ENOTEMPTY) {
		panic("os.IsExist(syscall.ENOTEMPTY) must be true")
	}

	// R4 #12: Depth-2 embedded iface > depth-3 concrete, open-coded defer, single-eval recv, new(tm.Time),
	//         top-level typed const shift, defined-type placeholder layout
	od2 := outerDepth2Iface{midWithIface: midWithIface{depthIfaceM: implDepthIfaceM{}}}
	var mcD2 mCaller = od2
	if od2.M() != 333 || mcD2.M() != 333 {
		panic(fmt.Sprintf("depth-2 embedded iface failed vs depth-3 concrete: direct=%d iface=%d", od2.M(), mcD2.M()))
	}
	deferRan := 0
	func() {
		bw := deferBumpWrap{deferBumpIface: deferBumpImpl{n: &deferRan}}
		defer bw.Bump()
	}()
	if deferRan != 1 {
		panic(fmt.Sprintf("open-coded defer on embedded iface did not run: %d", deferRan))
	}
	recvEvals := 0
	getOd2 := func() outerDepth2Iface {
		recvEvals++
		return od2
	}
	if getOd2().M() != 333 || recvEvals != 1 {
		panic(fmt.Sprintf("embedded iface recv evaluated %d times", recvEvals))
	}
	if new(tm.Time) == nil {
		panic("new(tm.Time) returned nil")
	}
	if r4HighU64>>shiftN != 1 {
		panic("top-level const r4HighU64 lost uint64 type")
	}
	var dn defNode
	dn.Y = 0x7788
	if u.Offsetof(dn.Y) != 24 || dn.Y != 0x7788 {
		panic(fmt.Sprintf("defined-type placeholder layout broken: off=%d Y=%x", u.Offsetof(dn.Y), dn.Y))
	}
}

// R5 regression types & constants
type r5RecA struct {
	*r5RecA
	*r5RecB
	Tag int
}
type r5RecB struct {
	*r5RecA
	*r5RecB
}
type r5FnHolder struct {
	Pad int
	cb  func(int) int
}
type r5PtrEmbFn struct {
	Head int
	*r5FnHolder
}
type r5RecFnF func(r5RecFnG) int
type r5RecFnG r5RecFnF
type r5EmbedSlice []int
type r5WrapSlice struct {
	r5EmbedSlice
}
type r5EmbedIface interface{ Ping() int }
type r5PingVal struct{ X int }

func (p r5PingVal) Ping() int { return p.X }

type r5WrapIface struct {
	r5EmbedIface
}
type r5DeferIface interface{ Record() }
type r5DeferImpl struct {
	dst *[]int
	v   int
}

func (d r5DeferImpl) Record() { *d.dst = append(*d.dst, d.v) }

type r5DeferWrap struct {
	r5DeferIface
}

const r5ConstA, r5ConstB = int(1), uint64(1) << 63

func testM12R5Regressions() {
	// 1. Legal pointer-recursive embed compiles in O(V+E)
	ra := &r5RecA{Tag: 7}
	ra.r5RecA = ra
	if ra.Tag != 7 {
		panic("r5RecA broken")
	}

	// 2. Map lookup with string concatenation key + GC pressure
	mkMapR5 := func() map[string]int { return map[string]int{"alpha": 33} }
	k1, k2 := "al", "pha"
	if v, ok := mkMapR5()[k1+k2]; !ok || v != 33 {
		panic(fmt.Sprintf("map concat lookup failed: v=%d ok=%v", v, ok))
	}

	// 3. Temporary stack-backed struct containing pointer-bearing array field across GC
	gotPtr := (struct {
		Pad int
		A   [1]*int
	}{0, [1]*int{freshHeapInt(55)}}).A[forceGCInt(0)]
	if *gotPtr != 55 {
		panic(fmt.Sprintf("temp stack struct array field UAF: got=%d", *gotPtr))
	}

	// 7. reflect RO: EMBED_RO -> STICKY_RO on Index and interface Elem
	ws := &r5WrapSlice{r5EmbedSlice: r5EmbedSlice{11, 22}}
	rvWsElem := reflect.ValueOf(ws).Elem().Field(0).Index(0)
	if rvWsElem.CanSet() {
		panic("Index of embedded unexported slice must become STICKY_RO (not settable)")
	}
	mustPanic("SetZero(embed-ro-slice-elem)", func() {
		rvWsElem.SetZero()
	})
	wi := &r5WrapIface{r5EmbedIface: &r5PingVal{X: 7}}
	rvWiField := reflect.ValueOf(wi).Elem().Field(0).Elem().Elem().Field(0)
	if rvWiField.CanSet() {
		panic("Elem of embedded unexported interface must become STICKY_RO (exported field via ptr not settable)")
	}
	mustPanic("SetZero(embed-ro-iface-elem-ptr-field)", func() {
		rvWiField.SetZero()
	})

	// 8. Pointer-embedded func field dereferences *r5FnHolder
	pef := r5PtrEmbFn{Head: 99, r5FnHolder: &r5FnHolder{Pad: 123, cb: func(x int) int { return x + 7 }}}
	if got := pef.cb(35); got != 42 {
		panic(fmt.Sprintf("ptr-embedded func field = %d, want 42", got))
	}

	// 9. Multi-name const per-value type inference (`r5ConstB` is `uint64`)
	sh := uint(63)
	if r5ConstA != 1 || r5ConstB>>sh != 1 {
		panic(fmt.Sprintf("multi-name const failed: A=%d B>>63=%d", r5ConstA, r5ConstB>>sh))
	}

	// 10. Recursive func placeholder convergence (`type F func(G) int; type G F`)
	var rf r5RecFnF = func(g r5RecFnG) int {
		if g == nil {
			return 19
		}
		return g(nil) + 1
	}
	var rg r5RecFnG = r5RecFnG(rf)
	if rf(rg) != 20 {
		panic("recursive func type broken")
	}

	// 12. `defer p.M()` snapshots embedded interface at registration time
	var deferLog []int
	func() {
		p := &r5DeferWrap{r5DeferIface: r5DeferImpl{dst: &deferLog, v: 10}}
		defer p.Record()
		p.r5DeferIface = r5DeferImpl{dst: &deferLog, v: 99}
	}()
	if len(deferLog) != 1 || deferLog[0] != 10 {
		panic(fmt.Sprintf("defer embedded iface did not snapshot at registration: %v", deferLog))
	}
}

func main() {
	testThreeIndexSlice()
	testThreeIndexSliceGcRooting()
	testSingleEvalIndexAssign()
	testRangeGcRooting()
	testUnsignedConstFoldAndDivMagic()
	testReflectAndJsonAndLargeFile()
	testComplexSmithDiv()
	testConcurrentRandAndM12R2()
	testM12R3Regressions()
	testM12R5Regressions()

	// Promoted-method depth-1 priority over depth-2
	ob := &outerBackend{}
	var ri runnerIface = ob
	if got := ri.Run(); got != 1 || ob.batches != 1 || ob.calls != 0 {
		panic(fmt.Sprintf("promoted method depth bug: got=%d batches=%d calls=%d", got, ob.batches, ob.calls))
	}

	// Per-file import alias isolation + mini Wasm LEB128 bytecode decode/exec
	if readBE32([]byte{0x00, 0x61, 0x73, 0x6d}) != 0x0061736d {
		panic("encoding/binary BigEndian failed")
	}
	// 0x94, 0x01 = LEB128(148); 0x16 = LEB128(22); 148 + 22 = 170
	wasmSum := decodeAndEvalMiniWasm([]byte{0x41, 0x94, 0x01, 0x41, 0x16, 0x6a})
	if wasmSum != 170 {
		panic(fmt.Sprintf("mini wasm eval = %d, want 170", wasmSum))
	}
	fmt.Println("M12_E2E_OK", wasmSum)
}
