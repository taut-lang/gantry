package main

import "encoding/json"

// Benchmark 8: encoding/json Marshal + Unmarshal round-trip throughput
// (2,000 full serialize + parse cycles on a tagged Go struct with nested slice).

type Order struct {
	ID     int      `json:"id"`
	Symbol string   `json:"symbol"`
	Qty    int      `json:"qty"`
	Active bool     `json:"active"`
	Tags   []string `json:"tags"`
}

func runJSONBench(iters int) int {
	acc := 0
	for i := 0; i < iters; i++ {
		src := Order{
			ID:     1000 + i,
			Symbol: "GANTRY-GO",
			Qty:    (i % 97) + 1,
			Active: (i & 1) == 0,
			Tags:   []string{"verified", "kova", "native"},
		}
		raw, err := json.Marshal(src)
		if err != nil {
			panic("marshal failed")
		}
		var dst Order
		if err := json.Unmarshal(raw, &dst); err != nil {
			panic("unmarshal failed")
		}
		acc += dst.ID + dst.Qty + len(dst.Tags) + len(raw)
	}
	return acc
}

func main() {
	println(runJSONBench(2000))
}
