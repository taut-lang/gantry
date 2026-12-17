package format_test

import (
	"go/format"
	"testing"
)

func TestFormatSource(t *testing.T) {
	src := []byte("package p\nfunc   add(a,b int)int{return a+b}\n")
	got, err := format.Source(src)
	if err != nil {
		t.Fatalf("format.Source: %v", err)
	}
	want := "package p\n\nfunc add(a, b int) int { return a + b }\n"
	if string(got) != want {
		t.Fatalf("got:\n%s\nwant:\n%s", string(got), want)
	}
}
