package strings_test

import (
	"strings"
	"testing"
)

func TestStringsCore(t *testing.T) {
	if !strings.HasPrefix("gantry-go", "gantry") || !strings.HasSuffix("gantry-go", "-go") {
		t.Fatal("Prefix/Suffix failed")
	}
	if strings.Count("bananas", "an") != 2 {
		t.Fatal("Count failed")
	}
	got := strings.Join(strings.Split(strings.TrimSpace("  a:b:c  "), ":"), "/")
	if got != "a/b/c" {
		t.Fatalf("got %q", got)
	}
	if strings.ReplaceAll("foo-bar-foo", "foo", "baz") != "baz-bar-baz" {
		t.Fatal("ReplaceAll failed")
	}
	var sb strings.Builder
	sb.WriteString("verified")
	sb.WriteByte('!')
	if sb.String() != "verified!" {
		t.Fatal("Builder failed")
	}
}
