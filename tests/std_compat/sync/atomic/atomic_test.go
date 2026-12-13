package atomic_test

import (
	"sync/atomic"
	"testing"
)

func TestAtomicCore(t *testing.T) {
	var a atomic.Int64
	a.Store(10)
	if a.Add(32) != 42 || a.Load() != 42 {
		t.Fatal("atomic.Int64 Add/Load failed")
	}
	if !a.CompareAndSwap(42, 99) || a.CompareAndSwap(42, 100) || a.Load() != 99 {
		t.Fatal("atomic.Int64 CAS failed")
	}
	var b atomic.Bool
	if b.Swap(true) || !b.Load() {
		t.Fatal("atomic.Bool Swap/Load failed")
	}
	var u atomic.Uint64
	u.Store(7)
	if u.Add(8) != 15 {
		t.Fatal("atomic.Uint64 failed")
	}
}
