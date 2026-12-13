package sort_test

import (
	"sort"
	"testing"
)

func TestSortCore(t *testing.T) {
	nums := []int{9, 1, 5, 3, 7, 2}
	sort.Ints(nums)
	if !sort.IntsAreSorted(nums) || nums[0] != 1 || nums[5] != 9 {
		t.Fatal("sort.Ints failed")
	}
	if sort.SearchInts(nums, 5) != 3 {
		t.Fatal("sort.SearchInts failed")
	}
	sort.Sort(sort.Reverse(sort.IntSlice(nums)))
	if nums[0] != 9 || nums[5] != 1 {
		t.Fatal("sort.Reverse failed")
	}
	type item struct {
		k int
		v string
	}
	xs := []item{{3, "c"}, {1, "a"}, {2, "b"}}
	sort.Slice(xs, func(i, j int) bool { return xs[i].k < xs[j].k })
	if xs[0].v != "a" || xs[1].v != "b" || xs[2].v != "c" {
		t.Fatal("sort.Slice failed")
	}
}
