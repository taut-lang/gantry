package bytes_test

import (
	"bytes"
	"testing"
)

func TestBytesCore(t *testing.T) {
	if !bytes.Equal([]byte("gantry"), []byte("gantry")) {
		t.Fatal("Equal failed")
	}
	if bytes.Index([]byte("hello gantry world"), []byte("gantry")) != 6 {
		t.Fatal("Index failed")
	}
	parts := bytes.Split([]byte("a,bb,ccc"), []byte(","))
	if len(parts) != 3 || !bytes.Equal(bytes.Join(parts, []byte("-")), []byte("a-bb-ccc")) {
		t.Fatal("Split/Join failed")
	}
	var buf bytes.Buffer
	buf.WriteString("go-")
	buf.Write([]byte("kova"))
	if buf.String() != "go-kova" {
		t.Fatalf("Buffer = %q", buf.String())
	}
}
