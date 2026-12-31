package main

import (
	"encoding/json"
	"fmt"
	"reflect"
	"runtime"
	"strings"
)

// ============================================================================
// 1. Compact Rel32 RTTI v2 + Deduplicated Fields + Batch Method Table + FuncTable v2
// ============================================================================

type MetricA struct {
	ID    int    `json:"id"`
	Label string `json:"label"`
	Score int64  `json:"score"`
}

// Identical field layout to MetricA (exercises field-slice deduplication in RTTI v2!)
type MetricB struct {
	ID    int    `json:"id"`
	Label string `json:"label"`
	Score int64  `json:"score"`
}

type EmbeddedBase struct {
	Tag string `json:"tag"`
}

type Envelope struct {
	EmbeddedBase
	A MetricA `json:"a"`
	B MetricB `json:"b"`
}

type Calc struct {
	Base int
}

func (c Calc) Add(x int) int   { return c.Base + x }
func (c Calc) Scale(k int) int { return c.Base * k }
func (c *Calc) Bump(d int) int { c.Base += d; return c.Base }
func (c Calc) hidden() int     { return -999 }

type Stepper interface {
	Step(x int) int
}

type ParityStepper struct {
	Offset int
}

func (p ParityStepper) Step(x int) int {
	if (x & 1) == 1 {
		return x*3 + p.Offset
	}
	return x/2 + p.Offset
}

//go:noinline
func traceHelper(depth int) (string, string, int) {
	if depth > 0 {
		return traceHelper(depth - 1)
	}
	var pcs [8]uintptr
	n := runtime.Callers(1, pcs[:])
	frames := runtime.CallersFrames(pcs[:n])
	fr, _ := frames.Next()
	fn := runtime.FuncForPC(fr.PC)
	fname := ""
	if fn != nil {
		fname = fn.Name()
	}
	return fname, fr.File, fr.Line
}

// ============================================================================
// 2. Budgeted IPA KnownBits/Parity & Range Specialization + Negative Controls
// ============================================================================

// Positive control 1: hot parity-branching helper (noinline so IPA specializes it, not inliner!)
//go:noinline
func parityDispatch(x int) int {
	if (x & 1) == 1 {
		return x*3 + 1
	}
	return x / 2
}

// Positive control 2: branch-edge bitmask refinement (`(x & 3) == 2`)
//go:noinline
func mod4Dispatch(x int) int {
	if (x & 3) == 2 {
		if (x & 1) == 0 {
			return x*5 + 7
		}
		return -99999
	}
	return x - 1
}

// Positive control 3: range-bounded lookup (`0 <= idx < 64`)
//go:noinline
func rangeLookup(tbl *[64]int, idx int) int {
	if idx < 0 || idx >= 64 {
		return -1
	}
	return tbl[idx] + (idx & 1)
}

// Negative control 1: called from BOTH odd, even, and dynamic runtime sites!
//go:noinline
func mixedParity(x int) int {
	if (x & 1) == 1 {
		return x + 100
	}
	return x + 200
}

// Negative control 3: recursive callee where parity flips (`x -> x - 1`) — MUST NOT specialize!
//go:noinline
func recParity(x int) int {
	if x <= 0 {
		return 0
	}
	add := 2
	if (x & 1) == 1 {
		add = 10
	}
	return add + recParity(x-1)
}

//go:noinline
func opaqueRuntimeInt(seed int) int {
	return (seed*1103515245 + 12345) >> 16
}

func testCompactRel32RttiAndFuncTable() {
	// Struct & field reflection (including deduplicated MetricA / MetricB + embedded Envelope)
	ta := reflect.TypeOf(MetricA{})
	tb := reflect.TypeOf(MetricB{})
	te := reflect.TypeOf(Envelope{})
	if ta.NumField() != 3 || tb.NumField() != 3 || te.NumField() != 3 {
		panic("bad NumField")
	}
	f0, ok := ta.FieldByName("Label")
	if !ok || f0.Tag.Get("json") != "label" {
		panic("bad MetricA.Label tag")
	}
	fb, ok := tb.FieldByName("Score")
	if !ok || fb.Tag.Get("json") != "score" {
		panic("bad MetricB.Score tag")
	}
	ftag, ok := te.FieldByName("Tag")
	if !ok || ftag.Tag.Get("json") != "tag" {
		panic("bad promoted Envelope.Tag")
	}

	// Method reflection (exercises batch Rel32 `@__gantry_rtti_meth_table` & exported-only filter!)
	tc := reflect.TypeOf(Calc{})
	tpc := reflect.TypeOf(&Calc{})
	if tc.NumMethod() != 2 || tpc.NumMethod() != 3 {
		panic(fmt.Sprintf("bad NumMethod: val=%d ptr=%d", tc.NumMethod(), tpc.NumMethod()))
	}
	if _, hasHidden := tc.MethodByName("hidden"); hasHidden {
		panic("unexported method exposed")
	}
	cv := reflect.ValueOf(Calc{Base: 10})
	addRes := cv.MethodByName("Add").Call([]reflect.Value{reflect.ValueOf(32)})
	if len(addRes) != 1 || addRes[0].Int() != 42 {
		panic("bad MethodByName(Add).Call")
	}
	cp := &Calc{Base: 7}
	bumpRes := reflect.ValueOf(cp).MethodByName("Bump").Call([]reflect.Value{reflect.ValueOf(5)})
	if len(bumpRes) != 1 || bumpRes[0].Int() != 12 || cp.Base != 12 {
		panic("bad ptr MethodByName(Bump).Call")
	}

	// Synthetic RTTI types (`SliceOf`, `ArrayOf`, `MapOf`, `PointerTo`)
	ti := reflect.TypeOf(int(0))
	tsl := reflect.SliceOf(ti)
	tarr := reflect.ArrayOf(4, ti)
	tmap := reflect.MapOf(reflect.TypeOf(""), ti)
	tptr := reflect.PointerTo(tarr)
	if tsl.Kind() != reflect.Slice || tarr.Kind() != reflect.Array || tarr.Len() != 4 ||
		tmap.Kind() != reflect.Map || tptr.Kind() != reflect.Ptr || tptr.Elem() != tarr {
		panic("bad synthetic RTTI types")
	}

	// JSON roundtrip over RTTI v2 descriptors
	orig := Envelope{
		EmbeddedBase: EmbeddedBase{Tag: "w4"},
		A:            MetricA{ID: 1, Label: "alpha", Score: 9001},
		B:            MetricB{ID: 2, Label: "beta", Score: -42},
	}
	raw, err := json.Marshal(orig)
	if err != nil {
		panic(err)
	}
	var dec Envelope
	if err := json.Unmarshal(raw, &dec); err != nil {
		panic(err)
	}
	if !reflect.DeepEqual(orig, dec) {
		panic(fmt.Sprintf("JSON roundtrip mismatch: %+v vs %+v", orig, dec))
	}

	// Self-relative 32B FuncTable v2 (`Callers`, `CallersFrames`, `FuncForPC`)
	fnName, fileName, line := traceHelper(1)
	if !strings.Contains(fnName, "traceHelper") || !strings.HasSuffix(fileName, "main.go") || line <= 0 {
		panic(fmt.Sprintf("bad FuncTable v2 trace: fn=%q file=%q line=%d", fnName, fileName, line))
	}
	fmt.Printf("RTTI_V2_OK fields=%d,%d methods=%d,%d json=%s trace=%s\n",
		ta.NumField(), tb.NumField(), tc.NumMethod(), tpc.NumMethod(), string(raw), "traceHelper")
}

func testIpaKnownBitsAndNegativeControls() {
	// Positive 1: odd loop (`i += 2`) & even loop (`j += 2`)
	oddSum := 0
	for i := 1; i < 2000; i += 2 {
		oddSum += parityDispatch(i)
	}
	evenSum := 0
	for j := 0; j < 2000; j += 2 {
		evenSum += parityDispatch(j)
	}

	// Positive 2: branch-edge bitmask refinement
	mod4Sum := 0
	for k := 0; k < 256; k++ {
		if (k & 3) == 2 {
			mod4Sum += mod4Dispatch(k)
		}
	}

	// Positive 3: bounded range specialization
	var tbl [64]int
	for i := 0; i < 64; i++ {
		tbl[i] = i*7 + 3
	}
	rangeSum := 0
	for i := 0; i < 64; i++ {
		rangeSum += rangeLookup(&tbl, i)
	}
	// Also test out-of-range dynamic call to original `rangeLookup`
	oorSum := rangeLookup(&tbl, -5) + rangeLookup(&tbl, 64)

	// Negative control 1: conflicting call sites + runtime dynamic input
	mixSum := 0
	for i := 1; i < 20; i += 2 {
		mixSum += mixedParity(i)
	}
	for i := 0; i < 20; i += 2 {
		mixSum += mixedParity(i)
	}
	for s := 0; s < 20; s++ {
		dyn := opaqueRuntimeInt(s) & 31
		mixSum += mixedParity(dyn)
	}

	// Negative control 2: indirect function variable & interface dispatch (`CallIndirect`)
	var fn func(int) int = parityDispatch
	indSum := fn(7) + fn(8) + fn(9) + fn(10)
	var stp Stepper = ParityStepper{Offset: 5}
	ifaceSum := stp.Step(7) + stp.Step(8)

	// Negative control 3: recursive parity-flipping function called with odd argument `11`
	recVal := recParity(11)

	fmt.Printf("IPA_KB_OK odd=%d even=%d mod4=%d range=%d oor=%d mix=%d ind=%d iface=%d rec=%d\n",
		oddSum, evenSum, mod4Sum, rangeSum, oorSum, mixSum, indSum, ifaceSum, recVal)
}

func main() {
	testCompactRel32RttiAndFuncTable()
	testIpaKnownBitsAndNegativeControls()
}
