package maphash_test

import (
	"hash/maphash"
	"testing"
)

func TestMapHashCore(t *testing.T) {
	seed := maphash.MakeSeed()
	var h1, h2 maphash.Hash
	h1.SetSeed(seed)
	h2.SetSeed(seed)
	h1.WriteString("gantry-phase4")
	h2.Write([]byte("gantry-"))
	h2.WriteString("phase4")
	if h1.Sum64() != h2.Sum64() {
		t.Fatalf("incremental hash mismatch: %x != %x", h1.Sum64(), h2.Sum64())
	}
	if maphash.String(seed, "gantry-phase4") != h1.Sum64() {
		t.Fatalf("String one-shot mismatch")
	}
	if maphash.Bytes(seed, []byte("gantry-phase4")) != h1.Sum64() {
		t.Fatalf("Bytes one-shot mismatch")
	}
}
