package filepath_test

import (
	"path/filepath"
	"testing"
)

func TestFilepathCore(t *testing.T) {
	if got := filepath.Clean("/a/b/../c/./d"); got != "/a/c/d" {
		t.Fatalf("Clean=%q", got)
	}
	if got := filepath.Join("dir", "sub", "file.go"); got != "dir/sub/file.go" {
		t.Fatalf("Join=%q", got)
	}
	if got := filepath.Ext("archive.tar.gz"); got != ".gz" {
		t.Fatalf("Ext=%q", got)
	}
	ok, err := filepath.Match("*.go", "main.go")
	if err != nil || !ok {
		t.Fatalf("Match: ok=%v err=%v", ok, err)
	}
}
