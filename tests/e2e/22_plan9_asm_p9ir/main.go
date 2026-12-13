package main

// Plan 9 assembly kernels backed by `asm_arm64.s`, `asm_amd64.s`, `asm_riscv64.s`,
// compiled directly to Kova KIR in-process via `taut-lang/p9ir` (zero `go tool asm`, zero cc, zero LLVM).
func add64(a, b uint64) uint64
func sumSlice(xs []uint64) uint64
func xorBlocks(dst, a, b []byte) int
func rotlMix64(x, k uint64) uint64

func refRotlMix64(x, k uint64) uint64 {
	rot := (x << 13) | (x >> 51)
	return (rot ^ k) + (x & k)
}

func main() {
	// 1. add64 with 64-bit wrap check
	s1 := add64(0x1122334455667788, 0x0011223344556677)
	if s1 != 0x1133557799bbddff {
		panic("add64 mismatch")
	}

	// 2. sumSlice over 16 elements + empty slice
	xs := make([]uint64, 16)
	var wantSum uint64
	for i := 0; i < len(xs); i++ {
		v := uint64(i+1) * 1001
		xs[i] = v
		wantSum += v
	}
	gotSum := sumSlice(xs)
	if gotSum != wantSum {
		panic("sumSlice mismatch")
	}
	if sumSlice(nil) != 0 {
		panic("sumSlice(nil) != 0")
	}

	// 3. Crypto/SIMD-style in-place byte-slice XOR (`xorBlocks`)
	a := []byte("gantry-p9ir-crypto-block-0123456")
	b := []byte("kova-kir-formal-verify-89abcdef!")
	dst := make([]byte, len(a))
	n := xorBlocks(dst, a, b)
	if n != len(a) {
		panic("xorBlocks length mismatch")
	}
	var xorCheck uint64
	for i := 0; i < len(a); i++ {
		if dst[i] != (a[i] ^ b[i]) {
			panic("xorBlocks byte mismatch")
		}
		xorCheck += uint64(dst[i])
	}
	// Asymmetric lengths: min(10, 32, 7) == 7
	dstSmall := make([]byte, 10)
	if xorBlocks(dstSmall, a, b[:7]) != 7 {
		panic("xorBlocks asymmetric min len mismatch")
	}
	for i := 0; i < 7; i++ {
		if dstSmall[i] != (a[i] ^ b[i]) {
			panic("xorBlocks asymmetric byte mismatch")
		}
	}

	// 4. Crypto 64-bit rotate-left + mix (`rotlMix64`) cross-checked against pure-Go reference
	var mixAcc uint64 = 0x9e3779b97f4a7c15
	for i := 0; i < 64; i++ {
		k := uint64(i)*0xbf58476d1ce4e5b9 + 0x94d049bb133111eb
		got := rotlMix64(mixAcc, k)
		want := refRotlMix64(mixAcc, k)
		if got != want {
			panic("rotlMix64 mismatch")
		}
		mixAcc = got
	}

	println("PASS 22_plan9_asm_p9ir:", s1, gotSum, n, xorCheck, mixAcc)
}
