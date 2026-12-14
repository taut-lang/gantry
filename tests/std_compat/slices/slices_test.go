package slices_test

import (
	"cmp"
	"slices"
	"testing"
)

func TestSlicesCore(t *testing.T) {
	xs := []int{5, 2, 8, 2, 1, 5, 3}
	slices.Sort(xs)
	if !slices.IsSorted(xs) {
		t.Fatal("slices.Sort failed")
	}
	xs = slices.Compact(xs)
	want := []int{1, 2, 3, 5, 8}
	if !slices.Equal(xs, want) {
		t.Fatalf("slices.Compact got %v, want %v", xs, want)
	}
	idx, found := slices.BinarySearch(xs, 5)
	if !found || idx != 3 {
		t.Fatalf("BinarySearch(5) = (%d, %v), want (3, true)", idx, found)
	}
	if !slices.Contains(xs, 8) || slices.Contains(xs, 99) {
		t.Fatal("slices.Contains failed")
	}
	cl := slices.Clone(xs)
	slices.Reverse(cl)
	if !slices.Equal(cl, []int{8, 5, 3, 2, 1}) {
		t.Fatalf("slices.Reverse got %v", cl)
	}
	slices.SortFunc(cl, func(a, b int) int { return cmp.Compare(a, b) })
	if !slices.Equal(cl, want) {
		t.Fatalf("slices.SortFunc got %v", cl)
	}
	cat := slices.Concat([]int{1, 2}, []int{3, 4})
	if !slices.Equal(cat, []int{1, 2, 3, 4}) {
		t.Fatalf("slices.Concat got %v", cat)
	}
}

func TestSlicesIterators(t *testing.T) {
	xs := []string{"a", "b", "c"}
	sumIdx := 0
	joined := ""
	for i, v := range slices.All(xs) {
		sumIdx += i
		joined += v
	}
	if sumIdx != 3 || joined != "abc" {
		t.Fatalf("slices.All got (%d, %q)", sumIdx, joined)
	}
	rev := ""
	for _, v := range slices.Backward(xs) {
		rev += v
	}
	if rev != "cba" {
		t.Fatalf("slices.Backward got %q, want cba", rev)
	}
}
