package main

import (
	"fmt"
	"structs"
	"unsafe"
)

type Base struct {
	ID int64
}

func (b *Base) Tag() int64 {
	return b.ID * 2
}

type Node struct {
	Base
	Count int32
	Flag  uint8
}

func (n Node) Weight() int64 {
	return n.ID + int64(n.Count)
}

func (n *Node) Bump(delta int32) {
	n.Count += delta
}

type CAligned struct {
	_ structs.HostLayout
	A uint8
	B int32
	C int64
}

func main() {
	n := Node{Base: Base{ID: 10}, Count: 5, Flag: 1}
	n.Bump(7)
	if n.ID != 10 || n.Count != 12 || n.Tag() != 20 || n.Weight() != 22 {
		panic("struct/embedded/method failed")
	}

	var ca CAligned
	sz := unsafe.Sizeof(ca)
	al := unsafe.Alignof(ca)
	offA := unsafe.Offsetof(ca.A)
	offB := unsafe.Offsetof(ca.B)
	offC := unsafe.Offsetof(ca.C)

	if sz != 16 || al != 8 || offA != 0 || offB != 4 || offC != 8 {
		panic("HostLayout/unsafe layout mismatch")
	}
	fmt.Println("02_STRUCTS_LAYOUT_PASS", n.Tag(), n.Weight(), sz, al, offB, offC)
}
