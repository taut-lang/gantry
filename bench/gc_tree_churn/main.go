package main

import "runtime"

// Benchmark 7: Tricolor GC allocation & reclamation churn
// (15 waves x 4,000 transient nodes = 60,000 heap objects + live root chain + runtime.GC()).

type gcNode struct {
	id   int64
	tag  int64
	next *gcNode
}

func runGCBench() int64 {
	var live *gcNode
	for i := int64(1); i <= 128; i++ {
		live = &gcNode{id: i, tag: i * 17, next: live}
	}
	var acc int64
	for w := int64(0); w < 15; w++ {
		var tmp *gcNode
		for i := int64(0); i < 4000; i++ {
			tmp = &gcNode{id: i + w, tag: i ^ w, next: tmp}
		}
		acc += tmp.id + tmp.tag
		tmp = nil
		if w%3 == 2 {
			runtime.GC()
		}
	}
	for p := live; p != nil; p = p.next {
		acc += p.id + p.tag
	}
	return acc
}

func main() {
	println(runGCBench())
}
