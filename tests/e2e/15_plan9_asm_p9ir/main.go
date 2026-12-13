package main

// Bodyless Go declarations backed by real Plan 9 `.s` files (`asm_arm64.s` / `asm_amd64.s`),
// translated directly to Kova KIR in-process via `taut-lang/p9ir` (zero Go assembler, zero cc, zero LLVM!).
func AddMul(a, b, c uint64) uint64
func XorMix(a, b uint64) uint64
func SumSlice(xs []uint64) uint64
func CountByteStr(s string, target byte) int

func main() {
	r1 := AddMul(17, 25, 3)
	if r1 != 126 {
		panic("AddMul failed")
	}

	r2 := XorMix(0x55AA, 0x33CC)
	// (0x55AA ^ 0x33CC) + (0x55AA & 0x33CC) == 0x6666 + 0x1188 == 0x77EE (30702)
	if r2 != 0x77EE {
		panic("XorMix failed")
	}

	nums := []uint64{10, 20, 30, 40, 50, 60}
	r3 := SumSlice(nums)
	if r3 != 210 {
		panic("SumSlice failed")
	}

	var empty []uint64
	if SumSlice(empty) != 0 {
		panic("SumSlice empty failed")
	}

	r4 := CountByteStr("abracadabra-gantry-p9ir", 'a')
	if r4 != 6 {
		panic("CountByteStr 'a' failed")
	}
	r5 := CountByteStr("abracadabra-gantry-p9ir", 'z')
	if r5 != 0 {
		panic("CountByteStr 'z' failed")
	}

	println("PASS 15_plan9_asm_p9ir:", r1, r2, r3, r4, r5)
}
