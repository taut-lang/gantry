package zlib_test

import (
	"bytes"
	"compress/zlib"
	"io"
	"testing"
)

func TestZlibRoundTrip(t *testing.T) {
	payload := bytes.Repeat([]byte("gantry-m12-zlib-roundtrip-0123456789"), 24)
	var buf bytes.Buffer
	zw := zlib.NewWriter(&buf)
	if _, err := zw.Write(payload); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := zw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	zr, err := zlib.NewReader(&buf)
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	got, err := io.ReadAll(zr)
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	if err := zr.Close(); err != nil {
		t.Fatalf("reader Close: %v", err)
	}
	if !bytes.Equal(got, payload) {
		t.Fatal("zlib roundtrip mismatch")
	}
}
