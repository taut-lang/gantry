package hex_test

import (
	"bytes"
	"encoding/hex"
	"testing"
)

func TestHexCore(t *testing.T) {
	src := []byte("Gantry+Kova=Fast")
	enc := hex.EncodeToString(src)
	if enc != "47616e7472792b4b6f76613d46617374" {
		t.Fatalf("EncodeToString = %q", enc)
	}
	if hex.EncodedLen(len(src)) != len(enc) {
		t.Fatal("EncodedLen mismatch")
	}
	dec, err := hex.DecodeString(enc)
	if err != nil || !bytes.Equal(dec, src) {
		t.Fatalf("DecodeString = (%q, %v)", dec, err)
	}
	if _, err := hex.DecodeString("zz"); err == nil {
		t.Fatal("DecodeString should reject invalid hex")
	}
	if _, err := hex.DecodeString("abc"); err != hex.ErrLength {
		t.Fatalf("odd length err = %v, want ErrLength", err)
	}
}
