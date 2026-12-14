package main

import (
	"inc_multipkg/pkg/codec"
	"inc_multipkg/pkg/graph"
	"inc_multipkg/pkg/mathx"
	"inc_multipkg/pkg/strx"
)

const buildSalt uint64 = 1

func main() {
	s1 := mathx.SumSeries(200)
	frames := []codec.Frame{
		{ID: 1, Payload: strx.RepeatHex(64)},
		{ID: 2, Payload: strx.RepeatHex(128)},
	}
	s2 := codec.EncodeChecksum(frames)
	nodes := []graph.Node{
		{ID: 1, Edges: []int{2, 3}},
		{ID: 2, Edges: []int{3, 4}},
		{ID: 3, Edges: []int{1, 4}},
	}
	s3 := graph.WalkScore(nodes)
	println(s1 ^ s2 ^ s3 ^ buildSalt)
}
