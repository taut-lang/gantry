package main

import (
	"cmd/compile/internal/syntax"
	"strings"
)

func main() {
	src := `//go:build darwin || linux || windows

package sample

import (
	"fmt"
	"unsafe"
)

const (
	KindZero = iota
	KindOne
	KindTwo
)

type Pair[K comparable, V any] struct {
	Key K
	Val V
}

type CmpFn[T any] = func(a, b T) int

func Sum[T ~int | ~int64](xs []T) T {
	var acc T
	for i := range len(xs) {
		acc += xs[i]
	}
	return acc
}

func (p *Pair[K, V]) Get() V {
	return p.Val
}
`
	var errCount int
	errh := func(err error) {
		errCount++
		println("SYNTAX ERR:", err.Error())
	}

	// 1. Parse in-memory Go 1.24-1.27 source via untouched GOROOT `cmd/compile/internal/syntax`
	//    + `go/build/constraint` + `strings.NewReader` (`io.Reader`)!
	f, err := syntax.Parse(syntax.NewFileBase("sample.go"), strings.NewReader(src), errh, nil, syntax.CheckBranches)
	if err != nil || errCount != 0 {
		panic("syntax.Parse failed")
	}
	if f.PkgName.Value != "sample" {
		panic("wrong package name")
	}

	var nImport, nConst, nType, nFunc int
	var gotSum, gotGet, gotPair, gotCmpFn bool
	for _, decl := range f.DeclList {
		switch d := decl.(type) {
		case *syntax.ImportDecl:
			nImport++
		case *syntax.ConstDecl:
			nConst++
		case *syntax.TypeDecl:
			nType++
			if d.Name.Value == "Pair" {
				gotPair = true
			} else if d.Name.Value == "CmpFn" {
				gotCmpFn = true
			}
		case *syntax.FuncDecl:
			nFunc++
			if d.Name.Value == "Sum" {
				gotSum = true
			} else if d.Name.Value == "Get" {
				gotGet = true
			}
		}
	}
	if nImport != 2 || nConst != 3 || nType != 2 || nFunc != 2 {
		println("DECL COUNTS:", nImport, nConst, nType, nFunc)
		panic("unexpected declaration counts")
	}
	if !gotPair || !gotCmpFn || !gotSum || !gotGet {
		panic("missing expected AST declaration names")
	}

	// 2. Walk the parsed AST with `syntax.Inspect` (which invokes `syntax.Walk` via `Visitor` interface!)
	nodeCount := 0
	syntax.Inspect(f, func(n syntax.Node) bool {
		if n != nil {
			nodeCount++
		}
		return true
	})
	if nodeCount < 40 {
		println("NODE COUNT TOO SMALL:", nodeCount)
		panic("syntax.Inspect failed")
	}

	// 3. Parse a REAL `.go` file from disk using `syntax.ParseFile` (`os.Open` + `io.Reader` + `defer f.Close()`)!
	f2, err2 := syntax.ParseFile("tests/e2e/01_basic/main.go", errh, nil, syntax.CheckBranches)
	if err2 != nil || errCount != 0 {
		panic("syntax.ParseFile failed")
	}
	if f2.PkgName.Value != "main" || len(f2.DeclList) < 3 {
		println("FILE2:", f2.PkgName.Value, len(f2.DeclList))
		panic("unexpected ParseFile AST")
	}

	println("PASS 16_goroot_syntax_native:", f.PkgName.Value, nImport, nConst, nType, nFunc, nodeCount, f2.PkgName.Value, len(f2.DeclList))
}
