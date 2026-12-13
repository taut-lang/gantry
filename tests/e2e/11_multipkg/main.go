package main

import (
	"fmt"

	"example.com/gantry_multipkg/calc"
)

func main() {
	ws := calc.WeightedSum(6, 5) // 6*7 + 5 = 47
	c := calc.Counter{Base: 10, Step: calc.DefaultStep}
	v1 := c.Advance(3)       // 10 + 21 = 31
	v2 := c.Advance(2)       // 31 + 14 = 45
	tot := combine(ws, v2)   // 47 + 90 = 137
	if ws != 47 || v1 != 31 || v2 != 45 || tot != 137 {
		panic("multipkg calculation mismatch")
	}
	fmt.Println("11_MULTIPKG_PASS", ws, v1, v2, tot)
}
