package main

import (
	"cmd/compile/internal/syntax"
	"cmd/compile/internal/types2"
	"fmt"
	"go/constant"
	"go/token"
	"math"
	"math/big"
	"strings"
)

const sampleValid = `package demo

const (
	Pi2 = 3.14 * 2
	Big = 1 << 100
	Msg = "hello" + " gantry"
)

type Adder interface {
	Add(int) int
}

type Base struct {
	Tag int
}

func (b *Base) GetTag() int {
	return b.Tag
}

type Counter struct {
	Base
	N int
}

func (c *Counter) Add(x int) int {
	c.N += x
	return c.N
}

func Sum[T ~int | ~float64](xs []T) T {
	var total T
	for _, x := range xs {
		total += x
	}
	return total
}

func Use(c *Counter) int {
	var a Adder = c
	s := Sum([]int{1, 2, 3, 4})
	return a.Add(s) + c.GetTag()
}
`

const sampleInvalid = `package bad

func AddOne(x int) int {
	return x + 1
}

func Broken() int {
	var x int = "not-an-int"
	return AddOne(x, 2)
}
`

func verifyMathAndBig() {
	if !math.IsNaN(math.NaN()) {
		panic("math.IsNaN failed")
	}
	if !math.IsInf(math.Inf(1), 1) || !math.IsInf(math.Inf(-1), -1) {
		panic("math.IsInf failed")
	}
	if math.Float64bits(1.5) != 0x3ff8000000000000 {
		panic("math.Float64bits failed")
	}
	if math.Float64frombits(0x400921fb54442d18) < 3.14159 {
		panic("math.Float64frombits failed")
	}
	frac, exp := math.Frexp(10.0)
	if math.Abs(math.Ldexp(frac, exp)-10.0) > 1e-12 {
		panic("math.Frexp/Ldexp failed")
	}

	one := big.NewInt(1)
	pow := new(big.Int).Lsh(one, 100)
	ans := new(big.Int).Add(pow, big.NewInt(42))
	if ans.String() != "1267650600228229401496703205418" {
		panic("math/big Lsh+Add failed: " + ans.String())
	}

	c1 := constant.MakeFromLiteral("3.14", token.FLOAT, 0)
	c2 := constant.MakeInt64(2)
	c3 := constant.BinaryOp(c1, token.MUL, c2)
	fv, _ := constant.Float64Val(c3)
	if math.Abs(fv-6.28) > 1e-9 {
		panic("go/constant Float64Val failed")
	}
}

func main() {
	verifyMathAndBig()

	f, err := syntax.Parse(syntax.NewFileBase("demo.go"), strings.NewReader(sampleValid), nil, nil, 0)
	if err != nil {
		panic("syntax parse valid failed: " + err.Error())
	}

	var errs []string
	conf := types2.Config{
		Error: func(e error) {
			errs = append(errs, e.Error())
		},
	}
	info := &types2.Info{
		Types: make(map[syntax.Expr]types2.TypeAndValue),
		Defs:  make(map[*syntax.Name]types2.Object),
	}
	pkg, err := conf.Check("demo", []*syntax.File{f}, info)
	if err != nil || len(errs) != 0 {
		panic("types2 valid check failed")
	}

	bigObj := pkg.Scope().Lookup("Big").(*types2.Const)
	bigStr := bigObj.Val().ExactString()
	if bigStr != "1267650600228229401496703205376" {
		panic("unexpected Big constant: " + bigStr)
	}

	piObj := pkg.Scope().Lookup("Pi2").(*types2.Const)
	piVal, _ := constant.Float64Val(piObj.Val())
	if math.Abs(piVal-6.28) > 1e-9 {
		panic("unexpected Pi2 constant")
	}

	msgObj := pkg.Scope().Lookup("Msg").(*types2.Const)
	msgStr := constant.StringVal(msgObj.Val())
	if msgStr != "hello gantry" {
		panic("unexpected Msg constant: " + msgStr)
	}

	counterObj := pkg.Scope().Lookup("Counter").(*types2.TypeName)
	ptrCounter := types2.NewPointer(counterObj.Type())
	addObj, _, _ := types2.LookupFieldOrMethod(ptrCounter, true, pkg, "Add")
	getTagObj, _, _ := types2.LookupFieldOrMethod(ptrCounter, true, pkg, "GetTag")
	if addObj == nil || getTagObj == nil {
		panic("Counter method lookup missing Add or promoted GetTag")
	}
	adderObj := pkg.Scope().Lookup("Adder").(*types2.TypeName)
	adderIface := adderObj.Type().Underlying().(*types2.Interface)
	if !types2.Implements(ptrCounter, adderIface) {
		panic("*Counter should implement Adder")
	}

	if len(info.Defs) < 10 || len(info.Types) < 10 {
		panic("types2.Info not populated")
	}

	f2, err := syntax.Parse(syntax.NewFileBase("bad.go"), strings.NewReader(sampleInvalid), nil, nil, 0)
	if err != nil {
		panic("syntax parse invalid failed: " + err.Error())
	}
	var badErrs []string
	conf2 := types2.Config{
		Error: func(e error) {
			badErrs = append(badErrs, e.Error())
		},
	}
	_, err2 := conf2.Check("bad", []*syntax.File{f2}, nil)
	if err2 == nil || len(badErrs) != 2 {
		panic(fmt.Sprintf("expected 2 type errors, got %d", len(badErrs)))
	}
	if !strings.Contains(badErrs[0], "cannot use") || !strings.Contains(badErrs[0], "as int value") {
		panic("unexpected first type error: " + badErrs[0])
	}
	if !strings.Contains(badErrs[1], "too many arguments") {
		panic("unexpected second type error: " + badErrs[1])
	}

	fmt.Printf("PASS 17_goroot_types2_native: big=%s pi2=%.2f msg=%s impl=true defs=%d types=%d bad_errs=%d\n",
		bigStr, piVal, msgStr, len(info.Defs), len(info.Types), len(badErrs))
}
