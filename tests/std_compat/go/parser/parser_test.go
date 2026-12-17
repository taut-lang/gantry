package parser_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"testing"
)

func TestParserAndAST(t *testing.T) {
	fset := token.NewFileSet()
	src := "package demo\nfunc Foo(x int) int { return x + 1 }\n"
	f, err := parser.ParseFile(fset, "demo.go", src, 0)
	if err != nil {
		t.Fatalf("ParseFile: %v", err)
	}
	if f.Name.Name != "demo" || len(f.Decls) != 1 {
		t.Fatalf("unexpected AST: pkg=%s decls=%d", f.Name.Name, len(f.Decls))
	}
	fn, ok := f.Decls[0].(*ast.FuncDecl)
	if !ok || fn.Name.Name != "Foo" {
		t.Fatalf("unexpected decl: %T", f.Decls[0])
	}
}
