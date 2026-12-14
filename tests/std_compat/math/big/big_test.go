package big_test

import (
	"math/big"
	"testing"
)

func TestBigIntAndRatCore(t *testing.T) {
	a, ok1 := new(big.Int).SetString("123456789012345678901234567890", 10)
	b, ok2 := new(big.Int).SetString("987654321098765432109876543210", 10)
	if !ok1 || !ok2 {
		t.Fatal("SetString failed")
	}
	sum := new(big.Int).Add(a, b)
	if sum.String() != "1111111110111111111011111111100" {
		t.Fatalf("Add = %s", sum.String())
	}
	prod := new(big.Int).Mul(big.NewInt(1000000007), big.NewInt(1000000009))
	if prod.String() != "1000000016000000063" {
		t.Fatalf("Mul = %s", prod.String())
	}
	r := new(big.Rat).Add(big.NewRat(1, 3), big.NewRat(1, 6))
	if r.RatString() != "1/2" {
		t.Fatalf("Rat Add = %s", r.RatString())
	}
}
