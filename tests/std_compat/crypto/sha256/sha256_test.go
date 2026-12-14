package sha256_test

import (
	"crypto/sha256"
	"encoding/hex"
	"testing"
)

func TestSHA256Core(t *testing.T) {
	sum := sha256.Sum256([]byte("abc"))
	got := hex.EncodeToString(sum[:])
	const want = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
	if got != want {
		t.Fatalf("Sum256(abc) = %s, want %s", got, want)
	}
	h := sha256.New()
	_, _ = h.Write([]byte("a"))
	_, _ = h.Write([]byte("bc"))
	if hex.EncodeToString(h.Sum(nil)) != want {
		t.Fatal("streaming Write/Sum mismatch")
	}
	sum224 := sha256.Sum224([]byte("abc"))
	if hex.EncodeToString(sum224[:]) != "23097d223405d8228642a477bda255b32aadbce4bda0b3f7e36c9da7" {
		t.Fatal("Sum224 mismatch")
	}
}
