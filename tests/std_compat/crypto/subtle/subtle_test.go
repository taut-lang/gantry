package subtle_test

import (
	"crypto/subtle"
	"testing"
)

func TestSubtleCore(t *testing.T) {
	if subtle.ConstantTimeCompare([]byte("gantry"), []byte("gantry")) != 1 {
		t.Fatal("expected equal")
	}
	if subtle.ConstantTimeCompare([]byte("gantry"), []byte("gantrz")) != 0 {
		t.Fatal("expected unequal")
	}
	if subtle.ConstantTimeSelect(1, 42, 99) != 42 || subtle.ConstantTimeSelect(0, 42, 99) != 99 {
		t.Fatal("ConstantTimeSelect failed")
	}
	if subtle.ConstantTimeEq(7, 7) != 1 || subtle.ConstantTimeEq(7, 8) != 0 {
		t.Fatal("ConstantTimeEq failed")
	}
	dst := make([]byte, 4)
	n := subtle.XORBytes(dst, []byte{0xaa, 0x55, 0x0f, 0xf0}, []byte{0xff, 0xff, 0x0f, 0x0f})
	if n != 4 || dst[0] != 0x55 || dst[1] != 0xaa || dst[2] != 0x00 || dst[3] != 0xff {
		t.Fatalf("XORBytes failed: %v", dst)
	}
}
