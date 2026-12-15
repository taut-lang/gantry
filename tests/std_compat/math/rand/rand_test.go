package rand_test

import (
	"math/rand"
	"testing"
)

func TestRandCore(t *testing.T) {
	r := rand.New(rand.NewSource(42))
	a := r.Int63()
	b := r.Int63()
	if a == b {
		t.Fatalf("deterministic source repeated: %d", a)
	}
	r2 := rand.New(rand.NewSource(42))
	if r2.Int63() != a || r2.Int63() != b {
		t.Fatal("same seed produced different sequence")
	}
	p := r.Perm(8)
	if len(p) != 8 {
		t.Fatalf("Perm(8) len = %d", len(p))
	}
	// Top-level runtime.rand backed convenience functions
	if x := rand.ExpFloat64(); x <= 0 {
		t.Fatalf("top-level ExpFloat64 = %v, want > 0", x)
	}
	if n := rand.Intn(100); n < 0 || n >= 100 {
		t.Fatalf("top-level Intn(100) = %d", n)
	}
}
