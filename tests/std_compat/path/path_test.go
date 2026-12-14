package path_test

import (
	"path"
	"testing"
)

func TestPathCore(t *testing.T) {
	if path.Clean("/a/b/../c/./d") != "/a/c/d" {
		t.Fatalf("Clean = %q", path.Clean("/a/b/../c/./d"))
	}
	if path.Join("a", "b", "../c") != "a/c" {
		t.Fatalf("Join = %q", path.Join("a", "b", "../c"))
	}
	if path.Dir("/a/b/c.go") != "/a/b" || path.Base("/a/b/c.go") != "c.go" || path.Ext("/a/b/c.go") != ".go" {
		t.Fatal("Dir/Base/Ext failed")
	}
	dir, file := path.Split("static/css/site.css")
	if dir != "static/css/" || file != "site.css" {
		t.Fatalf("Split = (%q, %q)", dir, file)
	}
	if !path.IsAbs("/usr/bin") || path.IsAbs("rel/path") {
		t.Fatal("IsAbs failed")
	}
	ok, err := path.Match("*.go", "main.go")
	if err != nil || !ok {
		t.Fatalf("Match = (%v, %v)", ok, err)
	}
	ok2, err2 := path.Match("a/?/c", "a/x/c")
	if err2 != nil || !ok2 {
		t.Fatalf("Match glob = (%v, %v)", ok2, err2)
	}
}
