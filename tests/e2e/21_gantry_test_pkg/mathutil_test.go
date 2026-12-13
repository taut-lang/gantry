package mathutil

import (
	"os"
	"testing"
)

var testMainRan bool

func TestMain(m *testing.M) {
	testMainRan = true
	os.Exit(m.Run())
}

func assertEq(tb testing.TB, got, want int) {
	tb.Helper()
	if got != want {
		tb.Fatalf("got %d, want %d", got, want)
	}
}

func TestAddAndInternal(t *testing.T) {
	if !testMainRan {
		t.Fatal("TestMain did not execute")
	}
	assertEq(t, Add(19, 23), 42)
	assertEq(t, Mul(6, 7), 42)
	assertEq(t, internalScale(4), 40)
	t.Logf("internal checks ok: %d", Add(19, 23))
}

func TestSubtestsAndCleanup(t *testing.T) {
	var order []int
	t.Run("cleanup_lifo", func(t *testing.T) {
		t.Cleanup(func() { order = append(order, 1) })
		t.Cleanup(func() { order = append(order, 2) })
		t.Cleanup(func() { order = append(order, 3) })
	})
	if len(order) != 3 || order[0] != 3 || order[1] != 2 || order[2] != 1 {
		t.Fatalf("cleanup LIFO wrong: %v", order)
	}
	t.Run("skip_case", func(t *testing.T) {
		t.Skip("intentionally skipped")
		t.Fatal("unreachable after Skip")
	})
}

func TestTempDir(t *testing.T) {
	if len(os.TempDir()) == 0 {
		t.Fatal("os.TempDir returned empty path")
	}
	dir := t.TempDir()
	if len(dir) == 0 {
		t.Fatal("TempDir returned empty path")
	}
	p := dir + "/probe.txt"
	if err := os.WriteFile(p, []byte("gantry-test-ok"), 0o644); err != nil {
		t.Fatalf("WriteFile failed: %v", err)
	}
	data, err := os.ReadFile(p)
	if err != nil {
		t.Fatalf("ReadFile failed: %v", err)
	}
	if string(data) != "gantry-test-ok" {
		t.Fatalf("read back %q, want gantry-test-ok", string(data))
	}
}
