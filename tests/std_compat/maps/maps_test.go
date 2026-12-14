package maps_test

import (
	"maps"
	"testing"
)

func TestMapsCore(t *testing.T) {
	a := map[string]int{"alpha": 1, "beta": 2, "gamma": 3}
	b := map[string]int{"gamma": 99}
	maps.Copy(b, a)
	if !maps.Equal(a, b) {
		t.Fatal("maps.Copy/Equal failed")
	}
	maps.DeleteFunc(b, func(k string, v int) bool { return v%2 == 0 })
	if len(b) != 2 || b["alpha"] != 1 || b["gamma"] != 3 {
		t.Fatalf("maps.DeleteFunc failed: len=%d", len(b))
	}
	if maps.Equal(a, b) {
		t.Fatal("maps.Equal should be false after delete")
	}
	eq := maps.EqualFunc(
		map[int]int{1: 10, 2: 20},
		map[int]int64{1: 10, 2: 20},
		func(v1 int, v2 int64) bool { return int64(v1) == v2 },
	)
	if !eq {
		t.Fatal("maps.EqualFunc failed")
	}
}

func TestMapsIterators(t *testing.T) {
	m := map[int]int{1: 10, 2: 20, 3: 30}
	kSum := 0
	for k := range maps.Keys(m) {
		kSum += k
	}
	vSum := 0
	for v := range maps.Values(m) {
		vSum += v
	}
	if kSum != 6 || vSum != 60 {
		t.Fatalf("maps.Keys/Values got (%d, %d), want (6, 60)", kSum, vSum)
	}
	c := maps.Collect(maps.All(m))
	if !maps.Equal(m, c) {
		t.Fatal("maps.Collect(maps.All(m)) failed")
	}
}
