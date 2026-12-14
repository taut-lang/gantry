package graph

import "inc_multipkg/pkg/mathx"

type Node struct {
	ID    int
	Edges []int
}

func WalkScore(nodes []Node) uint64 {
	var acc uint64
	for i := 0; i < len(nodes); i++ {
		n := nodes[i]
		for j := 0; j < len(n.Edges); j++ {
			acc += mathx.Mix64(uint64(n.ID*31 + n.Edges[j]))
		}
	}
	return acc
}
