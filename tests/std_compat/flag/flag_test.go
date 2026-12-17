package flag_test

import (
	"flag"
	"io"
	"testing"
)

func TestFlagSetParse(t *testing.T) {
	fs := flag.NewFlagSet("gantry", flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	count := fs.Int("n", 1, "count")
	verbose := fs.Bool("v", false, "verbose")
	name := fs.String("name", "default", "name")
	if err := fs.Parse([]string{"-n=42", "-v", "-name", "phase4", "pos1", "pos2"}); err != nil {
		t.Fatalf("Parse: %v", err)
	}
	if *count != 42 || !*verbose || *name != "phase4" {
		t.Fatalf("flags mismatch: n=%d v=%v name=%q", *count, *verbose, *name)
	}
	if fs.NArg() != 2 || fs.Arg(0) != "pos1" || fs.Arg(1) != "pos2" {
		t.Fatalf("args mismatch: %v", fs.Args())
	}
}
