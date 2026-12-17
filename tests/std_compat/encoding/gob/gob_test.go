package gob_test

import (
	"bytes"
	"encoding/gob"
	"testing"
)

type item struct {
	ID   int
	Name string
	Tags []string
}

func TestGobRoundTrip(t *testing.T) {
	var buf bytes.Buffer
	in := item{ID: 42, Name: "gantry", Tags: []string{"go", "taut"}}
	if err := gob.NewEncoder(&buf).Encode(in); err != nil {
		t.Fatalf("Encode: %v", err)
	}
	var out item
	if err := gob.NewDecoder(&buf).Decode(&out); err != nil {
		t.Fatalf("Decode: %v", err)
	}
	if out.ID != in.ID || out.Name != in.Name || len(out.Tags) != 2 || out.Tags[1] != "taut" {
		t.Fatalf("mismatch: %+v", out)
	}
}
