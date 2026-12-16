package base32_test

import (
	"encoding/base32"
	"testing"
)

func TestBase32Core(t *testing.T) {
	enc := base32.StdEncoding.EncodeToString([]byte("foobar"))
	if enc != "MZXW6YTBOI======" {
		t.Fatalf("StdEncoding = %q", enc)
	}
	dec, err := base32.StdEncoding.DecodeString(enc)
	if err != nil || string(dec) != "foobar" {
		t.Fatalf("DecodeString = %q, %v", string(dec), err)
	}
	noPad := base32.HexEncoding.WithPadding(base32.NoPadding)
	h := noPad.EncodeToString([]byte("gantry"))
	hb, err := noPad.DecodeString(h)
	if err != nil || string(hb) != "gantry" {
		t.Fatalf("HexEncoding NoPadding = %q, %v", string(hb), err)
	}
}
