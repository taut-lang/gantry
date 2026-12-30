package main

/*
#include <unistd.h>
*/
import "C"
import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"runtime"
	"sync"
	"sync/atomic"
)

type Svc struct {
	V int
}

func (s Svc) Keep(x int) int   { return s.V + x }
func (s Svc) Unused() int      { return s.V * 2 }
func (s Svc) hidden() int      { return s.V + 99 }
func (s *Svc) Bump(d int) int  { s.V += d; return s.V }
func (s *Svc) secret() int     { return -s.V }

type CustomStr int

func (c CustomStr) String() string {
	return fmt.Sprintf("CustomStr(%d)", int(c))
}

type CustomErr struct {
	Code int
}

func (e CustomErr) Error() string {
	return fmt.Sprintf("E%d", e.Code)
}

type Inner struct {
	Code int    `json:"code"`
	Note string `json:"note,omitempty"`
}

type FastPayload struct {
	ID       int      `json:"id"`
	Count    uint64   `json:"count,omitempty"`
	Active   bool     `json:"active,omitempty"`
	Title    string   `json:"title"`
	Tags     []string `json:"tags"`
	NilSlice []int    `json:"nil_slice"`
	EmptySl  []int    `json:"empty_sl"`
	OmitSl   []int    `json:"omit_sl,omitempty"`
	Meta     Inner    `json:"meta"`
	Ptr      *Inner   `json:"ptr,omitempty"`
	Skip     int      `json:"-"`
	priv     int
}

type CustomJSONVal struct {
	X int
}

func (c CustomJSONVal) MarshalJSON() ([]byte, error) {
	return []byte(fmt.Sprintf(`{"custom":%d}`, c.X*10)), nil
}

type CustomTextVal struct {
	Tag string
}

func (c CustomTextVal) MarshalText() ([]byte, error) {
	return []byte("TEXT:" + c.Tag), nil
}

type OuterWithCustom struct {
	A int           `json:"a"`
	C CustomJSONVal `json:"c"`
	T CustomTextVal `json:"t"`
}

type RawAndBytes struct {
	Raw  json.RawMessage `json:"raw"`
	Blob []byte          `json:"blob"`
}

type StrTagOnly struct {
	StrN int `json:"str_n,string"`
}

type BaseEmb struct {
	BaseID int `json:"base_id"`
}

type WithEmbedded struct {
	BaseEmb
	Extra string `json:"extra"`
}

func testAsymBarrierAndSTW() {
	var stopGC atomic.Int64
	var gcWG sync.WaitGroup
	gcWG.Add(1)
	go func() {
		defer gcWG.Done()
		for i := 0; i < 40 && stopGC.Load() == 0; i++ {
			runtime.GC()
		}
	}()

	var wg sync.WaitGroup
	var sum atomic.Int64
	for w := 0; w < 4; w++ {
		wg.Add(1)
		wid := int64(w + 1)
		go func() {
			defer wg.Done()
			var local int64
			for i := 0; i < 60; i++ {
				buf := make([]int64, 8)
				buf[0] = wid*100 + int64(i)
				buf[7] = buf[0] + 7
				// Blocking C call exercising asymmetric barrier enter/exit under concurrent STW GC
				pid := C.getpid()
				if pid <= 0 {
					panic("getpid failed")
				}
				if i%10 == 0 {
					C.usleep(50)
				}
				if buf[7]-buf[0] != 7 {
					panic("live slice corrupted across C call + STW GC")
				}
				local += buf[7] - buf[0]
			}
			sum.Add(local)
		}()
	}
	wg.Wait()
	stopGC.Store(1)
	gcWG.Wait()
	fmt.Println("ASYM_STW:", sum.Load())
}

func testReflectPruningAndDef334() {
	s := Svc{V: 10}
	_ = s.hidden()
	_ = (&s).secret()

	tv := reflect.TypeOf(s)
	tp := reflect.TypeOf(&s)
	mk, okK := tv.MethodByName("Keep")
	_, okH := tv.MethodByName("hidden")
	_, okMiss := tv.MethodByName("NoSuch")
	mb, okB := tp.MethodByName("Bump")
	_, okSec := tp.MethodByName("secret")

	// Alphabetical Method(i) and NumMethod() MUST exclude unexported methods (DEF-334)
	vNames := ""
	for i := 0; i < tv.NumMethod(); i++ {
		if i > 0 {
			vNames += ","
		}
		vNames += tv.Method(i).Name
	}
	pNames := ""
	for i := 0; i < tp.NumMethod(); i++ {
		if i > 0 {
			pNames += ","
		}
		pNames += tp.Method(i).Name
	}
	fmt.Println("REFL:", tv.NumMethod(), vNames, tp.NumMethod(), pNames,
		mk.Name, okK, okH, okMiss, mb.Name, okB, okSec)
}

func testStaticFmtAndNegativeControls() {
	// Fast specialized paths
	s0 := fmt.Sprintf("rodata-only")
	s1 := fmt.Sprintf("100%% ok")
	s2 := fmt.Sprintf("k=%s d=%d x=%x X=%X t=%t v=%v/%v",
		"hi", -42, 255, 255, true, false, "")
	s3 := fmt.Sprintf("min=%d max=%d z=%d u=%d negx=%x/%X/%x",
		math.MinInt64, math.MaxInt64, 0, uint64(1)<<63, -42, -42, math.MinInt64)
	s4 := fmt.Sprint("sp:", 12, " ", false)
	var b bytes.Buffer
	n, err := fmt.Fprintf(&b, "fp:%s=%d", "age", 77)
	if err != nil {
		panic(err)
	}

	// Fail-closed negative controls: custom Stringer/error, flags/width, dynamic fmt
	sc := fmt.Sprintf("str=%s val=%v err=%v", CustomStr(7), CustomStr(8), CustomErr{Code: 404})
	sf := fmt.Sprintf("pad=%04d sign=%+d left=%-4s flt=%.2f", 7, 9, "ab", 3.125)
	dynFmt := "dyn=%d:%s"
	sd := fmt.Sprintf(dynFmt, 123, "ok")
	sq := fmt.Sprintf("q=%q", "a\"b")

	fmt.Println("FMT0:", s0, "|", s1)
	fmt.Println("FMT2:", s2)
	fmt.Println("FMT3:", s3)
	fmt.Println("FMT4:", s4, "|", b.String(), n)
	fmt.Println("FMTC:", sc)
	fmt.Println("FMTF:", sf, "|", sd, "|", sq)
}

func mustJSON(v any) string {
	b, err := json.Marshal(v)
	if err != nil {
		panic(err)
	}
	return string(b)
}

func testStaticJSONAndNegativeControls() {
	// Fast specialized concrete struct calls
	p1 := FastPayload{
		ID:       42,
		Count:    9001,
		Active:   true,
		Title:    `a<b&c>"d"\e`,
		Tags:     []string{"go", "taut"},
		NilSlice: nil,
		EmptySl:  []int{},
		OmitSl:   nil,
		Meta:     Inner{Code: 7, Note: ""},
		Ptr:      &Inner{Code: 9, Note: "hi"},
		Skip:     777,
		priv:     888,
	}
	b1, err := json.Marshal(p1)
	if err != nil {
		panic(err)
	}
	p2 := FastPayload{
		ID:       0,
		Count:    0,
		Active:   false,
		Title:    "",
		Tags:     nil,
		NilSlice: nil,
		EmptySl:  []int{1, -2},
		OmitSl:   []int{5},
		Meta:     Inner{Code: 0, Note: "n"},
		Ptr:      nil,
	}
	b2, err := json.Marshal(p2)
	if err != nil {
		panic(err)
	}
	bSlice, err := json.Marshal([]int{10, -20, 30})
	if err != nil {
		panic(err)
	}
	var nilIntSl []int
	bNilSlice, err := json.Marshal(nilIntSl)
	if err != nil {
		panic(err)
	}

	// Fail-closed negative controls: custom Marshaler/TextMarshaler, RawMessage, []byte, ,string, embedded, NaN
	c1, err := json.Marshal(CustomJSONVal{X: 3})
	if err != nil {
		panic(err)
	}
	c2, err := json.Marshal(OuterWithCustom{A: 1, C: CustomJSONVal{X: 4}, T: CustomTextVal{Tag: "ok"}})
	if err != nil {
		panic(err)
	}
	c3, err := json.Marshal(RawAndBytes{
		Raw:  json.RawMessage(`[1,2]`),
		Blob: []byte("hi"),
	})
	if err != nil {
		panic(err)
	}
	cStrTag, err := json.Marshal(StrTagOnly{StrN: 55})
	if err != nil {
		panic(err)
	}
	cNum, err := json.Marshal(json.Number("3.14"))
	if err != nil {
		panic(err)
	}
	c4, err := json.Marshal(WithEmbedded{BaseEmb: BaseEmb{BaseID: 11}, Extra: "x"})
	if err != nil {
		panic(err)
	}
	_, nanErr := json.Marshal(math.NaN())
	if nanErr == nil {
		panic("expected NaN marshal error")
	}

	fmt.Println("JSON1:", string(b1))
	fmt.Println("JSON2:", string(b2))
	fmt.Println("JSONS:", string(bSlice), string(bNilSlice))
	fmt.Println("JSONC1:", string(c1))
	fmt.Println("JSONC2:", string(c2))
	fmt.Println("JSONC3:", string(c3), string(cStrTag), string(cNum))
	fmt.Println("JSONC4:", string(c4), "nanErr:", nanErr != nil)
	_ = mustJSON(Inner{Code: 1, Note: "via-any"})
}

func main() {
	testAsymBarrierAndSTW()
	testReflectPruningAndDef334()
	testStaticFmtAndNegativeControls()
	testStaticJSONAndNegativeControls()
	fmt.Println("37_ASYM_BARRIER_REFLECT_SPEC_PASS")
}
