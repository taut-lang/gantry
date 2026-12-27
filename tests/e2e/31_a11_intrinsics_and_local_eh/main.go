package main

import (
	"fmt"
	"math"
	"math/bits"
)

//go:noinline
func checkFloatBits(label string, got, want float64) {
	gb := math.Float64bits(got)
	wb := math.Float64bits(want)
	if math.IsNaN(want) {
		if !math.IsNaN(got) {
			panic(fmt.Sprintf("%s: got %v (0x%016x), want NaN", label, got, gb))
		}
		return
	}
	if gb != wb {
		panic(fmt.Sprintf("%s: got %v (0x%016x), want %v (0x%016x)", label, got, gb, want, wb))
	}
}

//go:noinline
func nonContractedMulAdd(a, b, c float64) float64 {
	return float64(a*b) + c
}

//go:noinline
func explicitFMA(a, b, c float64) float64 {
	return math.FMA(a, b, c)
}

//go:noinline
func testMathEdges() {
	negZero := math.Copysign(0, -1)
	posZero := 0.0
	posInf := math.Inf(1)
	negInf := math.Inf(-1)
	nan := math.NaN()

	// Sqrt edges
	checkFloatBits("Sqrt(2.25)", math.Sqrt(2.25), 1.5)
	checkFloatBits("Sqrt(+0)", math.Sqrt(posZero), posZero)
	checkFloatBits("Sqrt(-0)", math.Sqrt(negZero), negZero)
	checkFloatBits("Sqrt(+Inf)", math.Sqrt(posInf), posInf)
	checkFloatBits("Sqrt(-1)", math.Sqrt(-1.0), nan)
	checkFloatBits("Sqrt(NaN)", math.Sqrt(nan), nan)

	// Abs edges
	checkFloatBits("Abs(-3.5)", math.Abs(-3.5), 3.5)
	checkFloatBits("Abs(-0)", math.Abs(negZero), posZero)
	checkFloatBits("Abs(-Inf)", math.Abs(negInf), posInf)
	checkFloatBits("Abs(NaN)", math.Abs(nan), nan)

	// Floor / Ceil / Trunc edges
	checkFloatBits("Floor(2.7)", math.Floor(2.7), 2.0)
	checkFloatBits("Floor(-2.3)", math.Floor(-2.3), -3.0)
	checkFloatBits("Floor(-0)", math.Floor(negZero), negZero)
	checkFloatBits("Floor(+Inf)", math.Floor(posInf), posInf)
	checkFloatBits("Floor(-Inf)", math.Floor(negInf), negInf)
	checkFloatBits("Floor(NaN)", math.Floor(nan), nan)

	checkFloatBits("Ceil(2.3)", math.Ceil(2.3), 3.0)
	checkFloatBits("Ceil(-0.5)", math.Ceil(-0.5), negZero)
	checkFloatBits("Ceil(-0)", math.Ceil(negZero), negZero)
	checkFloatBits("Ceil(+Inf)", math.Ceil(posInf), posInf)
	checkFloatBits("Ceil(NaN)", math.Ceil(nan), nan)

	checkFloatBits("Trunc(2.9)", math.Trunc(2.9), 2.0)
	checkFloatBits("Trunc(-0.5)", math.Trunc(-0.5), negZero)
	checkFloatBits("Trunc(-2.9)", math.Trunc(-2.9), -2.0)
	checkFloatBits("Trunc(-0)", math.Trunc(negZero), negZero)
	checkFloatBits("Trunc(NaN)", math.Trunc(nan), nan)

	// Min / Max Go exact spec (including -Inf/+Inf precedence over NaN & ±0 sign!)
	checkFloatBits("Min(-Inf,NaN)", math.Min(negInf, nan), negInf)
	checkFloatBits("Min(NaN,-Inf)", math.Min(nan, negInf), negInf)
	checkFloatBits("Min(+Inf,NaN)", math.Min(posInf, nan), nan)
	checkFloatBits("Min(1,NaN)", math.Min(1.0, nan), nan)
	checkFloatBits("Min(-0,+0)", math.Min(negZero, posZero), negZero)
	checkFloatBits("Min(+0,-0)", math.Min(posZero, negZero), negZero)
	checkFloatBits("Min(3,5)", math.Min(3.0, 5.0), 3.0)

	checkFloatBits("Max(+Inf,NaN)", math.Max(posInf, nan), posInf)
	checkFloatBits("Max(NaN,+Inf)", math.Max(nan, posInf), posInf)
	checkFloatBits("Max(-Inf,NaN)", math.Max(negInf, nan), nan)
	checkFloatBits("Max(1,NaN)", math.Max(1.0, nan), nan)
	checkFloatBits("Max(-0,+0)", math.Max(negZero, posZero), posZero)
	checkFloatBits("Max(+0,-0)", math.Max(posZero, negZero), posZero)
	checkFloatBits("Max(-0,-0)", math.Max(negZero, negZero), negZero)
	checkFloatBits("Max(3,5)", math.Max(3.0, 5.0), 5.0)

	// Copysign
	checkFloatBits("Copysign(5,-1)", math.Copysign(5.0, -1.0), -5.0)
	checkFloatBits("Copysign(-5,+0)", math.Copysign(-5.0, posZero), 5.0)
	checkFloatBits("Copysign(0,-0)", math.Copysign(0.0, negZero), negZero)

	// A-11 v2 / DEF-295: Single-rounding math.FMA vs strict non-contracted a*b+c!
	// (1 + 2^-27) * (1 - 2^-27) - 1 == -2^-54 (FMA single rounding) vs 0.0 (a*b rounds to 1.0 first!)
	a := 1.0 + math.Ldexp(1.0, -27)
	b := 1.0 - math.Ldexp(1.0, -27)
	checkFloatBits("FMA single-round", explicitFMA(a, b, -1.0), -math.Ldexp(1.0, -54))
	checkFloatBits("float64(a*b)+c no-contract", nonContractedMulAdd(a, b, -1.0), 0.0)
}

//go:noinline
func testBitsEdges() {
	if bits.OnesCount64(0) != 0 || bits.OnesCount64(math.MaxUint64) != 64 {
		panic("OnesCount64")
	}
	if bits.OnesCount32(0) != 0 || bits.OnesCount32(math.MaxUint32) != 32 {
		panic("OnesCount32")
	}
	if bits.OnesCount16(0) != 0 || bits.OnesCount16(math.MaxUint16) != 16 || bits.OnesCount16(0xa55a) != 8 {
		panic("OnesCount16")
	}
	if bits.OnesCount8(0) != 0 || bits.OnesCount8(math.MaxUint8) != 8 || bits.OnesCount8(0x5a) != 4 {
		panic("OnesCount8")
	}
	if bits.LeadingZeros64(0) != 64 || bits.LeadingZeros64(1) != 63 || bits.LeadingZeros64(math.MaxUint64) != 0 {
		panic("LeadingZeros64")
	}
	if bits.LeadingZeros32(0) != 32 || bits.LeadingZeros32(1) != 31 || bits.LeadingZeros32(math.MaxUint32) != 0 {
		panic("LeadingZeros32")
	}
	if bits.LeadingZeros16(0) != 16 || bits.LeadingZeros16(1) != 15 || bits.LeadingZeros16(0x8000) != 0 {
		panic("LeadingZeros16")
	}
	if bits.LeadingZeros8(0) != 8 || bits.LeadingZeros8(1) != 7 || bits.LeadingZeros8(0x80) != 0 {
		panic("LeadingZeros8")
	}
	if bits.TrailingZeros64(0) != 64 || bits.TrailingZeros64(1<<63) != 63 || bits.TrailingZeros64(math.MaxUint64) != 0 {
		panic("TrailingZeros64")
	}
	if bits.TrailingZeros32(0) != 32 || bits.TrailingZeros32(1<<31) != 31 {
		panic("TrailingZeros32")
	}
	if bits.TrailingZeros16(0) != 16 || bits.TrailingZeros16(0x8000) != 15 || bits.TrailingZeros16(0x0010) != 4 {
		panic("TrailingZeros16")
	}
	if bits.TrailingZeros8(0) != 8 || bits.TrailingZeros8(0x80) != 7 || bits.TrailingZeros8(0x08) != 3 {
		panic("TrailingZeros8")
	}
	if bits.ReverseBytes64(0x0102030405060708) != 0x0807060504030201 {
		panic("ReverseBytes64")
	}
	if bits.ReverseBytes32(0x11223344) != 0x44332211 {
		panic("ReverseBytes32")
	}
	if bits.ReverseBytes16(0x1234) != 0x3412 {
		panic("ReverseBytes16")
	}
	if bits.RotateLeft64(0x8000000000000001, 1) != 0x0000000000000003 ||
		bits.RotateLeft64(0x8000000000000001, -1) != 0xc000000000000000 {
		panic("RotateLeft64")
	}
	if bits.RotateLeft32(0x80000001, 1) != 3 || bits.RotateLeft32(0x80000001, -1) != 0xc0000000 {
		panic("RotateLeft32")
	}
	if bits.RotateLeft16(0x8001, 1) != 3 || bits.RotateLeft16(0x8001, -1) != 0xc000 || bits.RotateLeft16(0x1234, -17) != 0x091a {
		panic("RotateLeft16")
	}
	if bits.RotateLeft8(0x81, 1) != 3 || bits.RotateLeft8(0x81, -1) != 0xc0 || bits.RotateLeft8(0x5a, -9) != 0x2d {
		panic("RotateLeft8")
	}
	if bits.Reverse64(0x8000000000000001) != 0x8000000000000001 || bits.Reverse32(0x12345678) != 0x1e6a2c48 {
		panic("Reverse")
	}
}

//go:noinline
func localPanicRecover(x uint64) (out uint64) {
	defer func() {
		if r := recover(); r != nil {
			out = x*17 + 29
		}
	}()
	if (x & 1) == 0 {
		panic("local")
	}
	return x*13 + 5
}

//go:noinline
func remotePanic() {
	panic("remote")
}

//go:noinline
func crossFnRecover(x uint64) (out uint64) {
	defer func() {
		if r := recover(); r != nil {
			out = x*19 + 3
		}
	}()
	if (x & 1) == 0 {
		remotePanic()
	}
	return x*7 + 1
}

//go:noinline
func nestedDeferPanicRecover() (got string) {
	defer func() {
		if r := recover(); r != nil {
			got = r.(string)
		}
	}()
	defer func() {
		panic("inner_defer")
	}()
	panic("outer_body")
}

func main() {
	testMathEdges()
	testBitsEdges()
	if localPanicRecover(4) != 4*17+29 || localPanicRecover(5) != 5*13+5 {
		panic("localPanicRecover")
	}
	if crossFnRecover(4) != 4*19+3 || crossFnRecover(5) != 5*7+1 {
		panic("crossFnRecover")
	}
	if nestedDeferPanicRecover() != "inner_defer" {
		panic("nestedDeferPanicRecover")
	}
	fmt.Println("31_A11_INTRINSICS_AND_LOCAL_EH_PASS")
}
