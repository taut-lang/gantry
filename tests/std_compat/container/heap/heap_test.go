package heap_test

import (
	"container/heap"
	"testing"
)

type intHeap []int

func (h intHeap) Len() int           { return len(h) }
func (h intHeap) Less(i, j int) bool { return h[i] < h[j] }
func (h intHeap) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *intHeap) Push(x any)        { *h = append(*h, x.(int)) }
func (h *intHeap) Pop() any {
	old := *h
	n := len(old)
	x := old[n-1]
	*h = old[:n-1]
	return x
}

func TestHeapCore(t *testing.T) {
	h := &intHeap{7, 2, 9, 1, 5}
	heap.Init(h)
	heap.Push(h, 3)
	heap.Push(h, 0)
	if (*h)[0] != 0 {
		t.Fatalf("min = %d, want 0", (*h)[0])
	}
	idx5 := -1
	for i, v := range *h {
		if v == 5 {
			idx5 = i
			break
		}
	}
	if idx5 < 0 {
		t.Fatal("missing 5 in heap")
	}
	(*h)[idx5] = -4
	heap.Fix(h, idx5)
	want := []int{-4, 0, 1, 2, 3, 7, 9}
	for i, w := range want {
		got := heap.Pop(h).(int)
		if got != w {
			t.Fatalf("pop[%d] = %d, want %d", i, got, w)
		}
	}
	if h.Len() != 0 {
		t.Fatalf("remaining len = %d", h.Len())
	}
}
