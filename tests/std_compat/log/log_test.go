package log_test

import (
	"bytes"
	"log"
	"strings"
	"testing"
)

func TestLogCore(t *testing.T) {
	var buf bytes.Buffer
	l := log.New(&buf, "[m12] ", log.Ldate|log.Ltime|log.Lshortfile)
	l.Printf("hello %d", 42)
	out := buf.String()
	if !strings.HasPrefix(out, "[m12] ") || !strings.Contains(out, "hello 42") {
		t.Fatalf("unexpected log output: %q", out)
	}
	buf.Reset()
	l.SetFlags(0)
	l.SetPrefix("pfx:")
	l.Println("plain")
	if buf.String() != "pfx:plain\n" {
		t.Fatalf("SetFlags(0) output = %q", buf.String())
	}
}
