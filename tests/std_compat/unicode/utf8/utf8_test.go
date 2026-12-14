package utf8_test

import (
	"testing"
	"unicode/utf8"
)

func TestUTF8Core(t *testing.T) {
	s := "Hi, 世界!"
	if !utf8.ValidString(s) {
		t.Fatal("ValidString failed on valid UTF-8")
	}
	if utf8.ValidString(string([]byte{0xff, 0xfe})) {
		t.Fatal("ValidString accepted invalid UTF-8")
	}
	if utf8.RuneCountInString(s) != 7 {
		t.Fatalf("RuneCountInString = %d, want 7", utf8.RuneCountInString(s))
	}
	r, sz := utf8.DecodeRuneInString(s[4:])
	if r != '世' || sz != 3 {
		t.Fatalf("DecodeRuneInString = (%U, %d), want ('世', 3)", r, sz)
	}
	rl, szl := utf8.DecodeLastRuneInString(s[:len(s)-1])
	if rl != '界' || szl != 3 {
		t.Fatalf("DecodeLastRuneInString = (%U, %d), want ('界', 3)", rl, szl)
	}
	var buf [4]byte
	n := utf8.EncodeRune(buf[:], '界')
	if n != 3 || string(buf[:n]) != "界" {
		t.Fatalf("EncodeRune = (%d, %q)", n, string(buf[:n]))
	}
	appended := utf8.AppendRune([]byte("go:"), '世')
	if string(appended) != "go:世" {
		t.Fatalf("AppendRune = %q", string(appended))
	}
}
