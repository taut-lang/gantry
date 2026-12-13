package io_compat_test

import (
	"bytes"
	"io"
	"strings"
	"testing"
)

func TestCopyAndReadAll(t *testing.T) {
	src := strings.NewReader("hello gantry io world")
	var dst bytes.Buffer
	n, err := io.Copy(&dst, src)
	if err != nil || n != 21 || dst.String() != "hello gantry io world" {
		t.Fatalf("Copy got (%d, %v, %q)", n, err, dst.String())
	}
	got, err := io.ReadAll(strings.NewReader("stream-data-123"))
	if err != nil || string(got) != "stream-data-123" {
		t.Fatalf("ReadAll got (%q, %v)", string(got), err)
	}
}

func TestLimitMultiTeeReaders(t *testing.T) {
	mr := io.MultiReader(strings.NewReader("abc"), strings.NewReader("def"), strings.NewReader("ghi"))
	lr := io.LimitReader(mr, 7)
	var teeBuf bytes.Buffer
	tr := io.TeeReader(lr, &teeBuf)
	got, err := io.ReadAll(tr)
	if err != nil || string(got) != "abcdefg" || teeBuf.String() != "abcdefg" {
		t.Fatalf("Multi+Limit+Tee got (%q, tee=%q, err=%v)", string(got), teeBuf.String(), err)
	}
}

func TestPipeStreaming(t *testing.T) {
	pr, pw := io.Pipe()
	go func() {
		_, _ = io.WriteString(pw, "chunk1-")
		_, _ = io.WriteString(pw, "chunk2")
		_ = pw.Close()
	}()
	got, err := io.ReadAll(pr)
	if err != nil || string(got) != "chunk1-chunk2" {
		t.Fatalf("Pipe got (%q, %v)", string(got), err)
	}
	_ = pr.Close()
}
