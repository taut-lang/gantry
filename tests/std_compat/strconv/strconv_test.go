package strconv_test

import (
	"errors"
	"strconv"
	"testing"
)

func TestStrconvCore(t *testing.T) {
	if strconv.Itoa(-12345) != "-12345" {
		t.Fatal("Itoa failed")
	}
	v, err := strconv.Atoi("67890")
	if err != nil || v != 67890 {
		t.Fatal("Atoi failed")
	}
	if _, err := strconv.ParseInt("not-a-num", 10, 64); !errors.Is(err, strconv.ErrSyntax) {
		t.Fatalf("expected ErrSyntax, got %v", err)
	}
	if strconv.FormatUint(0xdeadbeef, 16) != "deadbeef" {
		t.Fatal("FormatUint failed")
	}
	if strconv.Quote("a\tb") != `"a\tb"` {
		t.Fatalf("Quote = %s", strconv.Quote("a\tb"))
	}
}
