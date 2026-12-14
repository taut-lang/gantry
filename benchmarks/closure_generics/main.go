package main

type Pair[K int64 | uint64, V any] struct {
	Key K
	Val V
}

func qsort[T any](a []T, less func(T, T) bool) {
	if len(a) <= 1 {
		return
	}
	lo, hi := 0, len(a)-1
	pivot := a[len(a)/2]
	for lo <= hi {
		for less(a[lo], pivot) {
			lo++
		}
		for less(pivot, a[hi]) {
			hi--
		}
		if lo <= hi {
			a[lo], a[hi] = a[hi], a[lo]
			lo++
			hi--
		}
	}
	if hi > 0 {
		qsort(a[:hi+1], less)
	}
	if lo < len(a) {
		qsort(a[lo:], less)
	}
}

func mapReduce[T any, R any](a []T, init R, fn func(R, T) R) R {
	acc := init
	for i := 0; i < len(a); i++ {
		acc = fn(acc, a[i])
	}
	return acc
}

func main() {
	const N = 100000
	items := make([]Pair[uint64, uint64], N)
	var x uint64 = 0x123456789abcdef
	for i := 0; i < N; i++ {
		x = x*6364136223846793005 + 1442695040888963407
		items[i] = Pair[uint64, uint64]{Key: x ^ uint64(i), Val: uint64(i * 3 + 7)}
	}
	var cmpCount uint64
	qsort(items, func(a, b Pair[uint64, uint64]) bool {
		cmpCount++
		return a.Key < b.Key
	})
	salt := uint64(0x9e3779b97f4a7c15)
	sum := mapReduce(items, uint64(0), func(acc uint64, p Pair[uint64, uint64]) uint64 {
		return (acc*31 + p.Key ^ (p.Val + salt))
	})
	println(sum ^ cmpCount)
}
