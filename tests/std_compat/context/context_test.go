package context_test

import (
	"context"
	"errors"
	"testing"
)

type ctxKey string

func TestContextValuesAndCancel(t *testing.T) {
	bg := context.Background()
	if bg.Err() != nil {
		t.Fatal("Background.Err() should be nil")
	}
	if _, ok := bg.Deadline(); ok {
		t.Fatal("Background should have no deadline")
	}
	vctx := context.WithValue(bg, ctxKey("lang"), "gantry")
	if got, ok := vctx.Value(ctxKey("lang")).(string); !ok || got != "gantry" {
		t.Fatalf("WithValue got (%q, %v), want (gantry, true)", got, ok)
	}
	if vctx.Value(ctxKey("missing")) != nil {
		t.Fatal("missing key should be nil")
	}

	cctx, cancel := context.WithCancel(vctx)
	if cctx.Value(ctxKey("lang")).(string) != "gantry" {
		t.Fatal("child context lost parent value")
	}
	if cctx.Err() != nil {
		t.Fatal("uncanceled context has error")
	}
	cancel()
	if cctx.Err() != context.Canceled {
		t.Fatalf("canceled context Err = %v, want Canceled", cctx.Err())
	}
	select {
	case <-cctx.Done():
	default:
		t.Fatal("Done channel not closed after cancel")
	}
}

func TestContextCancelCauseAndWithoutCancel(t *testing.T) {
	boom := errors.New("custom cancel cause")
	cctx, cancel := context.WithCancelCause(context.Background())
	detached := context.WithoutCancel(context.WithValue(cctx, ctxKey("k"), 7))
	cancel(boom)
	if cctx.Err() != context.Canceled {
		t.Fatal("WithCancelCause Err should be Canceled")
	}
	if context.Cause(cctx) != boom {
		t.Fatalf("Cause = %v, want %v", context.Cause(cctx), boom)
	}
	if detached.Err() != nil {
		t.Fatal("WithoutCancel should not cancel with parent")
	}
	if detached.Value(ctxKey("k")).(int) != 7 {
		t.Fatal("WithoutCancel should preserve values")
	}
}
