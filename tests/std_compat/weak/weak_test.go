package weak_test

import (
	"runtime"
	"testing"
	"weak"
)

type box struct {
	val int
}

func TestWeakPointer(t *testing.T) {
	obj := &box{val: 77}
	wp := weak.Make(obj)
	got := wp.Value()
	if got == nil || got.val != 77 {
		t.Fatalf("expected live object, got %+v", got)
	}
	runtime.KeepAlive(obj)
}
