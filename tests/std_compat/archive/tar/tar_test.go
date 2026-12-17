package tar_test

import (
	"archive/tar"
	"bytes"
	"io"
	"testing"
)

func TestTarRoundTrip(t *testing.T) {
	var buf bytes.Buffer
	tw := tar.NewWriter(&buf)
	files := []struct {
		name string
		body string
	}{
		{"hello.txt", "hello gantry tar"},
		{"sub/data.bin", "0123456789abcdef"},
	}
	for _, f := range files {
		hdr := &tar.Header{
			Name: f.name,
			Mode: 0644,
			Size: int64(len(f.body)),
		}
		if err := tw.WriteHeader(hdr); err != nil {
			t.Fatalf("WriteHeader(%s): %v", f.name, err)
		}
		if _, err := tw.Write([]byte(f.body)); err != nil {
			t.Fatalf("Write(%s): %v", f.name, err)
		}
	}
	if err := tw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}

	tr := tar.NewReader(&buf)
	for _, want := range files {
		hdr, err := tr.Next()
		if err != nil {
			t.Fatalf("Next(%s): %v", want.name, err)
		}
		if hdr.Name != want.name {
			t.Fatalf("name=%q want=%q", hdr.Name, want.name)
		}
		got, err := io.ReadAll(tr)
		if err != nil {
			t.Fatalf("ReadAll(%s): %v", want.name, err)
		}
		if string(got) != want.body {
			t.Fatalf("body=%q want=%q", string(got), want.body)
		}
	}
	if _, err := tr.Next(); err != io.EOF {
		t.Fatalf("expected io.EOF, got %v", err)
	}
}
