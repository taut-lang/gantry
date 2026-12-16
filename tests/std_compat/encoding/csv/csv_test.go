package csv_test

import (
	"bytes"
	"encoding/csv"
	"strings"
	"testing"
)

func TestCSVRoundTrip(t *testing.T) {
	rows := [][]string{
		{"name", "lang", "note"},
		{"gantry", "taut", "native, \"verified\""},
		{"wasmvm", "go", "line1\nline2"},
	}
	var buf bytes.Buffer
	w := csv.NewWriter(&buf)
	if err := w.WriteAll(rows); err != nil {
		t.Fatalf("WriteAll: %v", err)
	}
	r := csv.NewReader(strings.NewReader(buf.String()))
	got, err := r.ReadAll()
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	if len(got) != len(rows) {
		t.Fatalf("row count = %d, want %d", len(got), len(rows))
	}
	for i := range rows {
		for j := range rows[i] {
			if got[i][j] != rows[i][j] {
				t.Fatalf("cell[%d][%d] = %q, want %q", i, j, got[i][j], rows[i][j])
			}
		}
	}
}
