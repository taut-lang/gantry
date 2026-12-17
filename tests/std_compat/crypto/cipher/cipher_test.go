package cipher_test

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"testing"
)

func TestAESGCMAndCTR(t *testing.T) {
	key := bytes.Repeat([]byte{0x42}, 16)
	block, err := aes.NewCipher(key)
	if err != nil {
		t.Fatalf("NewCipher: %v", err)
	}
	aead, err := cipher.NewGCM(block)
	if err != nil {
		t.Fatalf("NewGCM: %v", err)
	}
	nonce := make([]byte, aead.NonceSize())
	nonce[0] = 7
	aad := []byte("gantry-aad")
	msg := []byte("authenticated encryption payload")
	sealed := aead.Seal(nil, nonce, msg, aad)
	opened, err := aead.Open(nil, nonce, sealed, aad)
	if err != nil {
		t.Fatalf("GCM Open: %v", err)
	}
	if !bytes.Equal(opened, msg) {
		t.Fatalf("GCM mismatch: %q", opened)
	}

	iv := make([]byte, aes.BlockSize)
	enc := make([]byte, len(msg))
	cipher.NewCTR(block, iv).XORKeyStream(enc, msg)
	dec := make([]byte, len(msg))
	cipher.NewCTR(block, iv).XORKeyStream(dec, enc)
	if !bytes.Equal(dec, msg) {
		t.Fatalf("CTR mismatch: %q", dec)
	}
}
