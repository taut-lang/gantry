package fmt_compat_test

import (
	"bytes"
	"errors"
	"fmt"
	"testing"
)

type point struct {
	X int
	Y int
}

func (p point) String() string {
	return fmt.Sprintf("(%d,%d)", p.X, p.Y)
}

func TestSprintfFormattingAndVerbs(t *testing.T) {
	s := fmt.Sprintf("n=%d hex=%x str=%q ok=%t f=%.2f pt=%s", 42, 255, "hi", true, 3.25, point{3, 4})
	want := `n=42 hex=ff str="hi" ok=true f=3.25 pt=(3,4)`
	if s != want {
		t.Fatalf("Sprintf got %q want %q", s, want)
	}
	var buf bytes.Buffer
	if _, err := fmt.Fprintf(&buf, "%v %T", 7, 7); err != nil {
		t.Fatalf("Fprintf: %v", err)
	}
	if buf.String() != "7 int" {
		t.Fatalf("Fprintf got %q want %q", buf.String(), "7 int")
	}
}

func TestErrorfWrappingAndSscanf(t *testing.T) {
	base := errors.New("disk full")
	wrapped := fmt.Errorf("write failed: %w", base)
	if !errors.Is(wrapped, base) {
		t.Fatalf("errors.Is failed on fmt.Errorf %%w")
	}
	if wrapped.Error() != "write failed: disk full" {
		t.Fatalf("wrapped.Error() got %q", wrapped.Error())
	}
	var k string
	var v int
	n, err := fmt.Sscanf("count=128", "%5s=%d", &k, &v)
	if err != nil || n != 2 || k != "count" || v != 128 {
		t.Fatalf("Sscanf got (n=%d, err=%v, k=%q, v=%d)", n, err, k, v)
	}
}
