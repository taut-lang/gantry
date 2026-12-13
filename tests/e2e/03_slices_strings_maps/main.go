package main

import "fmt"

func main() {
	// Slices: make, append (SliceGrow), copy, subslice
	s := make([]int, 0, 2)
	for i := 1; i <= 20; i++ {
		s = append(s, i)
	}
	if len(s) != 20 || cap(s) < 20 {
		panic("slice grow failed")
	}
	sub := s[5:10]
	dst := make([]int, len(sub))
	copied := copy(dst, sub)
	if copied != 5 || dst[0] != 6 || dst[4] != 10 {
		panic("slice copy/subslice failed")
	}

	// Strings: concat, comparison, byte conversion
	greeting := "gantry" + "-" + "go1.24"
	if len(greeting) != 13 || greeting != "gantry-go1.24" || greeting[0] != 'g' {
		panic("string ops failed")
	}
	bs := []byte(greeting)
	bs[0] = 'G'
	capGreeting := string(bs)
	if capGreeting != "Gantry-go1.24" {
		panic("byte-string conversion failed")
	}

	// SwissTable maps: map[string]int and map[int]int (insert, lookup, comma-ok, grow, delete, clear)
	sm := make(map[string]int)
	sm["alpha"] = 10
	sm["beta"] = 20
	sm["gamma"] = 30
	v1, ok1 := sm["beta"]
	_, okMiss := sm["missing"]
	if !ok1 || v1 != 20 || okMiss || len(sm) != 3 {
		panic("map[string]int failed")
	}
	delete(sm, "beta")
	if len(sm) != 2 {
		panic("map delete failed")
	}

	im := make(map[int]int)
	for k := 0; k < 40; k++ {
		im[k] = k * k
	}
	if len(im) != 40 || im[7] != 49 || im[39] != 1521 {
		panic("map[int]int grow/lookup failed")
	}
	iterSum := 0
	for k, v := range im {
		if v != k*k {
			panic("map iter mismatch")
		}
		iterSum += k
	}
	if iterSum != 780 {
		panic("map iter sum mismatch")
	}
	clear(im)
	if len(im) != 0 {
		panic("map clear failed")
	}
	fmt.Println("03_SLICES_STRINGS_MAPS_PASS", len(s), capGreeting, len(sm), iterSum)
}
