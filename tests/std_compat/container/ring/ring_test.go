package ring_test

import (
	"container/ring"
	"testing"
)

func TestRingCore(t *testing.T) {
	r := ring.New(5)
	for i := 0; i < r.Len(); i++ {
		r.Value = i + 1
		r = r.Next()
	}
	sum := 0
	r.Do(func(v any) {
		sum += v.(int)
	})
	if sum != 15 {
		t.Fatalf("sum = %d, want 15", sum)
	}
	if r.Move(2).Value.(int) != 3 {
		t.Fatal("Move(2) mismatch")
	}
	sub := r.Unlink(2)
	if r.Len() != 3 || sub.Len() != 2 {
		t.Fatalf("Unlink lens = %d, %d", r.Len(), sub.Len())
	}
	r.Link(sub)
	if r.Len() != 5 {
		t.Fatalf("Link len = %d, want 5", r.Len())
	}
}
