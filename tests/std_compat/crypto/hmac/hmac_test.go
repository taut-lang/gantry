package hmac_test

import (
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
	"testing"
)

func TestHMACSHA256RFC4231(t *testing.T) {
	// RFC 4231 Test Case 2: key = "Jefe", data = "what do ya want for nothing?"
	mac := hmac.New(sha256.New, []byte("Jefe"))
	_, _ = mac.Write([]byte("what do ya want for nothing?"))
	got := mac.Sum(nil)
	const wantHex = "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
	if hex.EncodeToString(got) != wantHex {
		t.Fatalf("HMAC-SHA256 = %x, want %s", got, wantHex)
	}
	wantBytes, _ := hex.DecodeString(wantHex)
	if !hmac.Equal(got, wantBytes) {
		t.Fatal("hmac.Equal returned false for equal MACs")
	}
	wantBytes[0] ^= 1
	if hmac.Equal(got, wantBytes) {
		t.Fatal("hmac.Equal returned true for mismatched MACs")
	}
}
