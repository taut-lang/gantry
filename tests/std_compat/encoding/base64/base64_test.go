package base64_test

import (
	"bytes"
	"encoding/base64"
	"testing"
)

func TestBase64Core(t *testing.T) {
	inputs := []string{"", "f", "fo", "foo", "foob", "fooba", "foobar", "Gantry Go Compiler"}
	wants := []string{"", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy", "R2FudHJ5IEdvIENvbXBpbGVy"}
	for i, in := range inputs {
		got := base64.StdEncoding.EncodeToString([]byte(in))
		if got != wants[i] {
			t.Fatalf("StdEncoding(%q) = %q, want %q", in, got, wants[i])
		}
		dec, err := base64.StdEncoding.DecodeString(got)
		if err != nil || !bytes.Equal(dec, []byte(in)) {
			t.Fatalf("DecodeString(%q) = (%q, %v)", got, dec, err)
		}
	}
	raw := base64.RawURLEncoding.EncodeToString([]byte{0xfb, 0xff, 0xfe})
	if raw != "-__-" {
		t.Fatalf("RawURLEncoding = %q, want -__-", raw)
	}
	if _, err := base64.StdEncoding.DecodeString("!!!"); err == nil {
		t.Fatal("DecodeString should reject invalid base64")
	}
}
