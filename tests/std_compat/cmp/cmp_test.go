package cmp_test

import (
	"cmp"
	"math"
	"testing"
)

func TestCmpCore(t *testing.T) {
	if cmp.Compare(1, 2) != -1 || cmp.Compare(2, 2) != 0 || cmp.Compare(3, 2) != 1 {
		t.Fatal("int Compare mismatch")
	}
	if cmp.Compare("a", "b") != -1 || cmp.Compare("z", "a") != 1 {
		t.Fatal("string Compare mismatch")
	}
	if !cmp.Less(1.5, 2.5) || cmp.Less(2.5, 1.5) {
		t.Fatal("float64 Less mismatch")
	}
	nan := math.NaN()
	if !cmp.Less(nan, 0.0) || cmp.Compare(nan, nan) != 0 || cmp.Compare(nan, -1.0) != -1 {
		t.Fatal("NaN ordering mismatch")
	}
	if got := cmp.Or("", "", "fallback", "later"); got != "fallback" {
		t.Fatalf("Or = %q, want fallback", got)
	}
	if got := cmp.Or(0, 0, 42, 99); got != 42 {
		t.Fatalf("Or int = %d, want 42", got)
	}
}
