package math_test

import (
	"math"
	"testing"
)

func approx(a, b, eps float64) bool {
	return math.Abs(a-b) <= eps
}

func TestMathCore(t *testing.T) {
	if !approx(math.Sqrt(144.0), 12.0, 1e-12) {
		t.Fatalf("Sqrt(144) = %v", math.Sqrt(144.0))
	}
	if !approx(math.Pow(2.0, 10.0), 1024.0, 1e-12) {
		t.Fatalf("Pow(2,10) = %v", math.Pow(2.0, 10.0))
	}
	if math.Floor(3.9) != 3.0 || math.Ceil(3.1) != 4.0 || math.Trunc(-3.9) != -3.0 {
		t.Fatal("Floor/Ceil/Trunc failed")
	}
	if !approx(math.Sin(math.Pi/2), 1.0, 1e-12) || !approx(math.Cos(0.0), 1.0, 1e-12) {
		t.Fatal("Sin/Cos failed")
	}
	if !approx(math.Log(math.E), 1.0, 1e-12) || !approx(math.Exp(0.0), 1.0, 1e-12) {
		t.Fatal("Log/Exp failed")
	}
	if !math.IsNaN(math.NaN()) || !math.IsInf(math.Inf(1), 1) || !math.IsInf(math.Inf(-1), -1) {
		t.Fatal("NaN/Inf checks failed")
	}
	bits := math.Float64bits(1.5)
	if bits != 0x3ff8000000000000 || math.Float64frombits(bits) != 1.5 {
		t.Fatalf("Float64bits roundtrip failed: %x", bits)
	}
	f, exp := math.Frexp(8.0)
	if f != 0.5 || exp != 4 || math.Ldexp(f, exp) != 8.0 {
		t.Fatalf("Frexp/Ldexp failed: (%v, %d)", f, exp)
	}
}
