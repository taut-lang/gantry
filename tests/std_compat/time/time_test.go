package time_test

import (
	"testing"
	"time"
)

func TestTimeParseFormatAndDuration(t *testing.T) {
	ts, err := time.Parse(time.RFC3339, "2026-05-10T12:34:56Z")
	if err != nil {
		t.Fatalf("Parse: %v", err)
	}
	if ts.Year() != 2026 || ts.Month() != time.May || ts.Day() != 10 {
		t.Fatalf("unexpected date: %v", ts)
	}
	ts2 := ts.Add(2*time.Hour + 30*time.Minute)
	if ts2.Format(time.RFC3339) != "2026-05-10T15:04:56Z" {
		t.Fatalf("Format=%q", ts2.Format(time.RFC3339))
	}
	d, err := time.ParseDuration("1h15m30s")
	if err != nil || d != 4530*time.Second {
		t.Fatalf("ParseDuration=%v err=%v", d, err)
	}
}
