package gzip_test

import (
	"bytes"
	"compress/gzip"
	"io"
	"testing"
)

func TestGzipRoundTrip(t *testing.T) {
	payload := bytes.Repeat([]byte("gantry-m12-gzip-conformance-payload!"), 32)
	var buf bytes.Buffer
	gw := gzip.NewWriter(&buf)
	gw.Name = "sample.txt"
	gw.Comment = "m12"
	if _, err := gw.Write(payload); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := gw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	gr, err := gzip.NewReader(&buf)
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	if gr.Name != "sample.txt" || gr.Comment != "m12" {
		t.Fatalf("header mismatch: %q %q", gr.Name, gr.Comment)
	}
	got, err := io.ReadAll(gr)
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	if err := gr.Close(); err != nil {
		t.Fatalf("reader Close: %v", err)
	}
	if !bytes.Equal(got, payload) {
		t.Fatalf("roundtrip mismatch: len=%d want=%d", len(got), len(payload))
	}
}
