package md5_test

import (
	"crypto/md5"
	"encoding/hex"
	"testing"
)

func TestMD5Core(t *testing.T) {
	sum := md5.Sum([]byte("message digest"))
	got := hex.EncodeToString(sum[:])
	if got != "f96b697d7cb7938d525a2f31aaf161d0" {
		t.Fatalf("md5.Sum = %s", got)
	}
	h := md5.New()
	_, _ = h.Write([]byte("message "))
	_, _ = h.Write([]byte("digest"))
	if hex.EncodeToString(h.Sum(nil)) != got {
		t.Fatal("md5 streaming mismatch")
	}
}
