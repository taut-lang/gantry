package list_test

import (
	"container/list"
	"testing"
)

func TestListCore(t *testing.T) {
	l := list.New()
	e4 := l.PushBack(4)
	e1 := l.PushFront(1)
	l.InsertBefore(3, e4)
	l.InsertAfter(2, e1)
	if l.Len() != 4 {
		t.Fatalf("len = %d, want 4", l.Len())
	}
	want := []int{1, 2, 3, 4}
	idx := 0
	for e := l.Front(); e != nil; e = e.Next() {
		if e.Value.(int) != want[idx] {
			t.Fatalf("elem[%d] = %v, want %d", idx, e.Value, want[idx])
		}
		idx++
	}
	l.MoveToFront(e4)
	if l.Front().Value.(int) != 4 {
		t.Fatal("MoveToFront failed")
	}
	removed := l.Remove(e1)
	if removed.(int) != 1 || l.Len() != 3 {
		t.Fatal("Remove failed")
	}
}
