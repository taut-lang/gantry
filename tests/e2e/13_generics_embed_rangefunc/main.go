package main

import "fmt"

func assertEq(cond bool, msg string) {
	if !cond {
		fmt.Println("13_generics_embed_rangefunc FAILED:", msg)
		panic("13_generics_embed_rangefunc FAILED: " + msg)
	}
}

// --- 1. Embedded structs (value + pointer embedding) & method values/expressions ---
type Base struct {
	ID    int
	Label string
}

func (b Base) Score(mult int) int {
	return b.ID * mult
}

type Meta struct {
	Tag string
}

func (m *Meta) Describe() string {
	return "meta:" + m.Tag
}

type Widget struct {
	Base
	*Meta
	Count int
}

func (w *Widget) Inc(d int) int {
	w.Count += d
	return w.Count
}

type Scorer interface {
	Score(int) int
}

// --- 2. Go 1.24 Generics with constraint type-element inference (`S ~[]E`) ---
type IntList []int

func FilterSlice[S ~[]E, E any](s S, keep func(E) bool) S {
	var out S
	for _, x := range s {
		if keep(x) {
			out = append(out, x)
		}
	}
	return out
}

type Pair[A, B any] struct {
	First  A
	Second B
}

func (p Pair[A, B]) Swap() Pair[B, A] {
	return Pair[B, A]{First: p.Second, Second: p.First}
}

// --- 3. Go 1.23+ range-over-func (`Seq` & `Seq2`) ---
func countSeq(n int) func(func(int) bool) {
	return func(yield func(int) bool) {
		for i := 0; i < n; i++ {
			if !yield(i) {
				return
			}
		}
	}
}

func pairSeq(xs []string) func(func(int, string) bool) {
	return func(yield func(int, string) bool) {
		for i, v := range xs {
			if !yield(i, v) {
				return
			}
		}
	}
}

func findFirstOver(limit int) int {
	for v := range countSeq(100) {
		if v > limit {
			return v
		}
	}
	return -1
}

// --- 4. Named return values + naked return + defer mutation ---
func computeWithDeferredBonus(x int) (total int, tag string) {
	defer func() {
		total += 10
		tag = "done"
	}()
	total = x * 3
	return
}

// --- 5. Switch fallthrough + labeled break/continue + multi-type & nil type switch ---
func classifySwitch(n int) int {
	acc := 0
	switch n {
	case 1:
		acc += 10
		fallthrough
	case 2:
		acc += 20
	default:
		acc += 1
	}
	return acc
}

func describeAny(v any) string {
	switch x := v.(type) {
	case nil:
		return "nil"
	case int, int32:
		return "integer"
	case string:
		return "str:" + x
	default:
		return "other"
	}
}

func main() {
	// 1. Struct embedding (value & pointer) + promoted fields/methods + method values/exprs
	w := &Widget{
		Base:  Base{ID: 7, Label: "core"},
		Meta:  &Meta{Tag: "v1"},
		Count: 5,
	}
	assertEq(w.ID == 7 && w.Label == "core" && w.Tag == "v1", "promoted fields")
	assertEq(w.Score(6) == 42, "promoted value method")
	assertEq(w.Describe() == "meta:v1", "promoted ptr method")
	mvInc := w.Inc
	assertEq(mvInc(3) == 8 && w.Count == 8, "method value mutation")
	var sc Scorer = w
	imv := sc.Score
	assertEq(imv(4) == 28, "interface method value")
	meScore := Base.Score
	assertEq(meScore(Base{ID: 9}, 5) == 45, "method expression T.M")
	meInc := (*Widget).Inc
	assertEq(meInc(w, 2) == 10 && w.Count == 10, "method expression (*T).M")

	// 2. Generics + constraint inference + generic struct methods
	evens := FilterSlice(IntList{1, 2, 3, 4, 5, 6}, func(v int) bool { return v%2 == 0 })
	assertEq(len(evens) == 3 && evens[0] == 2 && evens[1] == 4 && evens[2] == 6, "FilterSlice S ~[]E")
	p := Pair[string, int]{First: "age", Second: 99}
	ps := p.Swap()
	assertEq(ps.First == 99 && ps.Second == "age", "Pair.Swap")

	// 3. Go 1.23+ range-over-func (break, continue, mutation, early return)
	sum := 0
	for v := range countSeq(10) {
		if v%2 == 1 {
			continue
		}
		if v == 8 {
			break
		}
		sum += v
	}
	assertEq(sum == 12, "range-over-func Seq break/continue")
	joined := ""
	idxSum := 0
	for i, s := range pairSeq([]string{"go", "taut", "kova"}) {
		idxSum += i
		joined += s
	}
	assertEq(idxSum == 3 && joined == "gotautkova", "range-over-func Seq2")
	assertEq(findFirstOver(17) == 18, "range-over-func early return")

	// 4. Named return + defer mutation
	tot, tg := computeWithDeferredBonus(11)
	assertEq(tot == 43 && tg == "done", "named return + defer")

	// 5. Switch fallthrough + labeled break/continue + type switch (multi-type & nil)
	assertEq(classifySwitch(1) == 30 && classifySwitch(2) == 20 && classifySwitch(9) == 1, "switch fallthrough")
	gridSum := 0
Outer:
	for i := range 5 {
		for j := range 5 {
			if j == 2 {
				continue Outer
			}
			if i == 3 && j == 1 {
				break Outer
			}
			gridSum += i*10 + j
		}
	}
	// i=0: 0+1=1; i=1: 10+11=21; i=2: 20+21=41; i=3: 30 (breaks at j=1) => 93
	assertEq(gridSum == 93, "labeled break/continue + range N")
	assertEq(describeAny(nil) == "nil" && describeAny(7) == "integer" && describeAny("ok") == "str:ok", "type switch")

	// 6. Full multi-byte UTF-8 string/rune/byte conversions + append(b, s...) + min/max/clear
	s := "Go语言🚀"
	var offsets []int
	var runes []rune
	for i, r := range s {
		offsets = append(offsets, i)
		runes = append(runes, r)
	}
	assertEq(len(offsets) == 5 && offsets[0] == 0 && offsets[1] == 1 && offsets[2] == 2 && offsets[3] == 5 && offsets[4] == 8, "UTF-8 range byte offsets")
	assertEq(runes[0] == 'G' && runes[2] == '语' && runes[3] == '言' && runes[4] == '🚀', "UTF-8 range runes")
	assertEq(string('中') == "中", "string(rune)")
	rs := []rune(s)
	assertEq(len(rs) == 5 && string(rs) == s, "[]rune <-> string roundtrip")
	buf := append([]byte("hi:"), "🚀"...)
	assertEq(string(buf) == "hi:🚀", "append([]byte, string...)")
	dst := make([]byte, len(buf))
	nc := copy(dst, buf)
	assertEq(nc == len(buf) && string(dst) == "hi:🚀", "copy")
	assertEq(min(9, 2, 7) == 2 && max(9, 2, 7) == 9, "min/max")
	clear(dst)
	assertEq(dst[0] == 0 && dst[len(dst)-1] == 0, "clear slice")

	fmt.Println("PASS 13_generics_embed_rangefunc: all Go 1.24-1.27 features verified")
}
