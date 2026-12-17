package fs_test

import (
	"io/fs"
	"testing"
	"testing/fstest"
)

func TestFSWalkAndRead(t *testing.T) {
	m := fstest.MapFS{
		"a.txt":     &fstest.MapFile{Data: []byte("alpha")},
		"sub/b.txt": &fstest.MapFile{Data: []byte("beta")},
	}
	got, err := fs.ReadFile(m, "sub/b.txt")
	if err != nil || string(got) != "beta" {
		t.Fatalf("ReadFile: got=%q err=%v", string(got), err)
	}
	var paths []string
	err = fs.WalkDir(m, ".", func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !d.IsDir() {
			paths = append(paths, p)
		}
		return nil
	})
	if err != nil || len(paths) != 2 || paths[0] != "a.txt" || paths[1] != "sub/b.txt" {
		t.Fatalf("WalkDir: paths=%v err=%v", paths, err)
	}
}
