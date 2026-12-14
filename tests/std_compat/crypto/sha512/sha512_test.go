package sha512_test

import (
	"crypto/sha512"
	"encoding/hex"
	"testing"
)

func TestSHA512Core(t *testing.T) {
	sum := sha512.Sum512([]byte("abc"))
	got := hex.EncodeToString(sum[:])
	const want = "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
	if got != want {
		t.Fatalf("Sum512(abc) = %s, want %s", got, want)
	}
	sum384 := sha512.Sum384([]byte("abc"))
	if len(sum384) != 48 {
		t.Fatalf("Sum384 len = %d", len(sum384))
	}
}
