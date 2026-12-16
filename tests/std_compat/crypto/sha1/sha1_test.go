package sha1_test

import (
	"crypto/sha1"
	"encoding/hex"
	"fmt"
	"testing"
)

func TestSHA1Core(t *testing.T) {
	sum := sha1.Sum([]byte("abc"))
	const want = "a9993e364706816aba3e25717850c26c9cd0d89d"
	if hex.EncodeToString(sum[:]) != want {
		t.Fatalf("Sum(abc) = %x, want %s", sum[:], want)
	}
	// Also exercises reflect.Value.Bytes on [20]byte array via fmt.Sprintf("%x", sum)
	if fmt.Sprintf("%x", sum) != want {
		t.Fatalf("Sprintf(%%x, [20]byte) = %q, want %q", fmt.Sprintf("%x", sum), want)
	}
	h := sha1.New()
	_, _ = h.Write([]byte("a"))
	_, _ = h.Write([]byte("bc"))
	if hex.EncodeToString(h.Sum(nil)) != want {
		t.Fatal("streaming SHA-1 mismatch")
	}
}
