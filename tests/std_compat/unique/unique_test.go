package unique_test

import (
	"testing"
	"unique"
)

func TestUniqueHandle(t *testing.T) {
	h1 := unique.Make("gantry-phase4")
	h2 := unique.Make("gantry-" + "phase4")
	h3 := unique.Make("other")
	if h1 != h2 {
		t.Fatal("equal strings produced distinct handles")
	}
	if h1 == h3 {
		t.Fatal("distinct strings produced equal handles")
	}
	if h1.Value() != "gantry-phase4" {
		t.Fatalf("Value=%q", h1.Value())
	}
}
