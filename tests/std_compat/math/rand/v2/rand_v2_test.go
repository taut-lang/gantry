package randv2_test

import (
	"math/rand/v2"
	"testing"
)

func TestRandV2DeterministicPCG(t *testing.T) {
	r1 := rand.New(rand.NewPCG(1, 2))
	r2 := rand.New(rand.NewPCG(1, 2))
	for i := 0; i < 16; i++ {
		a, b := r1.Uint64(), r2.Uint64()
		if a != b {
			t.Fatalf("step %d: %d != %d", i, a, b)
		}
	}
	v := r1.IntN(100)
	if v < 0 || v >= 100 {
		t.Fatalf("IntN out of range: %d", v)
	}
}
