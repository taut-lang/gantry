package multipart_test

import (
	"bytes"
	"io"
	"mime/multipart"
	"testing"
)

func TestMultipartRoundTrip(t *testing.T) {
	var buf bytes.Buffer
	mw := multipart.NewWriter(&buf)
	if err := mw.WriteField("lang", "go"); err != nil {
		t.Fatalf("WriteField: %v", err)
	}
	fw, err := mw.CreateFormFile("doc", "hello.txt")
	if err != nil {
		t.Fatalf("CreateFormFile: %v", err)
	}
	if _, err := io.WriteString(fw, "phase4 multipart"); err != nil {
		t.Fatalf("WriteString: %v", err)
	}
	boundary := mw.Boundary()
	if err := mw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}

	mr := multipart.NewReader(&buf, boundary)
	p1, err := mr.NextPart()
	if err != nil || p1.FormName() != "lang" {
		t.Fatalf("part1: %v", err)
	}
	d1, _ := io.ReadAll(p1)
	if string(d1) != "go" {
		t.Fatalf("part1 body=%q", string(d1))
	}
	p2, err := mr.NextPart()
	if err != nil || p2.FileName() != "hello.txt" {
		t.Fatalf("part2: %v", err)
	}
	d2, _ := io.ReadAll(p2)
	if string(d2) != "phase4 multipart" {
		t.Fatalf("part2 body=%q", string(d2))
	}
}
