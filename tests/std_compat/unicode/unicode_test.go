package unicode_test

import (
	"testing"
	"unicode"
)

func TestUnicodeCore(t *testing.T) {
	if !unicode.IsLetter('A') || !unicode.IsLetter('世') || !unicode.IsLetter('Ω') {
		t.Fatal("IsLetter failed")
	}
	if unicode.IsLetter('7') || unicode.IsLetter(' ') {
		t.Fatal("IsLetter false positive")
	}
	if !unicode.IsDigit('9') || unicode.IsDigit('a') {
		t.Fatal("IsDigit failed")
	}
	if !unicode.IsSpace('\t') || !unicode.IsSpace('\n') || unicode.IsSpace('x') {
		t.Fatal("IsSpace failed")
	}
	if unicode.ToUpper('g') != 'G' || unicode.ToLower('Z') != 'z' {
		t.Fatal("ToUpper/ToLower failed")
	}
	if unicode.SimpleFold('A') != 'a' || unicode.SimpleFold('a') != 'A' {
		t.Fatal("SimpleFold failed")
	}
	if !unicode.In('世', unicode.Han) || unicode.In('A', unicode.Han) {
		t.Fatal("unicode.In(Han) failed")
	}
}
