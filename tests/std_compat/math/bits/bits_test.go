package bits_test

import (
	"math/bits"
	"testing"
)

func TestBitsCore(t *testing.T) {
	if bits.OnesCount64(0xF0F0_0F0F_AAAA_5555) != 32 {
		t.Fatal("OnesCount64 failed")
	}
	if bits.LeadingZeros64(1) != 63 || bits.TrailingZeros64(1<<17) != 17 {
		t.Fatal("Leading/TrailingZeros64 failed")
	}
	if bits.RotateLeft32(0x12345678, 8) != 0x34567812 {
		t.Fatal("RotateLeft32 failed")
	}
	if bits.ReverseBytes32(0x01020304) != 0x04030201 {
		t.Fatal("ReverseBytes32 failed")
	}
	hi, lo := bits.Mul64(1<<40, 1<<30)
	if hi != 1<<6 || lo != 0 {
		t.Fatalf("Mul64 = (%d, %d)", hi, lo)
	}
	q, r := bits.Div64(1, 0, 3)
	if q == 0 || r >= 3 {
		t.Fatalf("Div64 = (%d, %d)", q, r)
	}
	panicked := false
	func() {
		defer func() {
			if recover() != nil {
				panicked = true
			}
		}()
		bits.Div32(0, 1, 0)
	}()
	if !panicked {
		t.Fatal("Div32 by zero did not panic")
	}
}
