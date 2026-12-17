package aes_test

import (
	"bytes"
	"crypto/aes"
	"encoding/hex"
	"testing"
)

func TestAES128Block(t *testing.T) {
	// FIPS 197 Appendix B test vector
	key, _ := hex.DecodeString("2b7e151628aed2a6abf7158809cf4f3c")
	pt, _ := hex.DecodeString("3243f6a8885a308d313198a2e0370734")
	wantCt, _ := hex.DecodeString("3925841d02dc09fbdc118597196a0b32")

	block, err := aes.NewCipher(key)
	if err != nil {
		t.Fatalf("NewCipher: %v", err)
	}
	if block.BlockSize() != aes.BlockSize {
		t.Fatalf("BlockSize=%d", block.BlockSize())
	}
	ct := make([]byte, aes.BlockSize)
	block.Encrypt(ct, pt)
	if !bytes.Equal(ct, wantCt) {
		t.Fatalf("Encrypt=%x want=%x", ct, wantCt)
	}
	dec := make([]byte, aes.BlockSize)
	block.Decrypt(dec, ct)
	if !bytes.Equal(dec, pt) {
		t.Fatalf("Decrypt=%x want=%x", dec, pt)
	}
}
