package zip_test

import (
	"archive/zip"
	"bytes"
	"io"
	"testing"
)

func TestZipRoundTrip(t *testing.T) {
	var buf bytes.Buffer
	zw := zip.NewWriter(&buf)
	w, err := zw.Create("greeting.txt")
	if err != nil {
		t.Fatalf("Create: %v", err)
	}
	want := "gantry phase4 zip conformance payload"
	if _, err := io.WriteString(w, want); err != nil {
		t.Fatalf("WriteString: %v", err)
	}
	if err := zw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}

	zr, err := zip.NewReader(bytes.NewReader(buf.Bytes()), int64(buf.Len()))
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	if len(zr.File) != 1 || zr.File[0].Name != "greeting.txt" {
		t.Fatalf("unexpected files: %d", len(zr.File))
	}
	rc, err := zr.File[0].Open()
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	got, err := io.ReadAll(rc)
	rc.Close()
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	if string(got) != want {
		t.Fatalf("got=%q want=%q", string(got), want)
	}
}
