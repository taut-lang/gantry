package ed25519_test

import (
	"crypto/ed25519"
	"testing"
)

func TestEd25519SignVerify(t *testing.T) {
	seed := make([]byte, ed25519.SeedSize)
	for i := range seed {
		seed[i] = byte(i*7 + 3)
	}
	priv := ed25519.NewKeyFromSeed(seed)
	pub := priv.Public().(ed25519.PublicKey)
	msg := []byte("gantry ed25519 conformance")
	sig := ed25519.Sign(priv, msg)
	if !ed25519.Verify(pub, msg, sig) {
		t.Fatal("Verify failed on valid signature")
	}
	sig[0] ^= 0xff
	if ed25519.Verify(pub, msg, sig) {
		t.Fatal("Verify succeeded on tampered signature")
	}
}
