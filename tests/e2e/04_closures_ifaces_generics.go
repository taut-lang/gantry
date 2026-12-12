package main

import "fmt"

type Shape interface {
	Area() int
}

type Rect struct {
	W, H int
}

func (r Rect) Area() int {
	return r.W * r.H
}

type Square struct {
	S int
}

func (sq Square) Area() int {
	return sq.S * sq.S
}

func describe(sh Shape) int {
	switch v := sh.(type) {
	case Rect:
		return v.W + v.H
	case Square:
		return v.S * 4
	default:
		return -1
	}
}

func Sum[T ~int | ~int64](xs []T) T {
	var total T
	for _, x := range xs {
		total += x
	}
	return total
}

type Box[T any] struct {
	Val T
}

func (b *Box[T]) Get() T {
	return b.Val
}

// Go 1.24 generic type alias!
type IntBox[T any] = Box[T]

func makeAdder(base int) func(int) int {
	acc := base
	return func(d int) int {
		acc += d
		return acc
	}
}

func main() {
	// Capturing mutable closure
	add := makeAdder(10)
	c1 := add(5)
	c2 := add(7)
	if c1 != 15 || c2 != 22 {
		panic("closure failed")
	}

	// Interface dynamic dispatch + type assertion + type switch
	var s1 Shape = Rect{W: 4, H: 6}
	var s2 Shape = Square{S: 5}
	if s1.Area() != 24 || s2.Area() != 25 {
		panic("interface dispatch failed")
	}
	rVal, okR := s1.(Rect)
	_, okBad := s1.(Square)
	if !okR || rVal.W != 4 || okBad {
		panic("type assertion failed")
	}
	if describe(s1) != 10 || describe(s2) != 20 {
		panic("type switch failed")
	}

	// Generics: generic function, generic struct + method, Go 1.24 generic type alias
	nums := []int{2, 4, 6, 8}
	total := Sum[int](nums)
	totalInferred := Sum(nums)
	bx := IntBox[int]{Val: 77}
	if total != 20 || totalInferred != 20 || bx.Get() != 77 {
		panic("generics failed")
	}
	fmt.Println("04_CLOSURES_IFACES_GENERICS_PASS", c2, s1.Area(), s2.Area(), total, bx.Get())
}
