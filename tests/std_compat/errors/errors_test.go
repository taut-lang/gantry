package errors_test

import (
	"errors"
	"fmt"
	"testing"
)

type customErr struct {
	code int
	msg  string
}

func (e *customErr) Error() string { return e.msg }

func TestErrorsCore(t *testing.T) {
	base := errors.New("root cause")
	other := errors.New("other")
	if !errors.Is(base, base) || errors.Is(base, other) {
		t.Fatal("basic errors.Is failed")
	}
	w1 := fmt.Errorf("wrap1: %w", base)
	w2 := fmt.Errorf("wrap2: %w", w1)
	if !errors.Is(w2, base) || errors.Is(w2, other) {
		t.Fatal("wrapped errors.Is failed")
	}
	ce := &customErr{code: 42, msg: "custom"}
	wce := fmt.Errorf("outer: %w", ce)
	var got *customErr
	if !errors.As(wce, &got) || got == nil || got.code != 42 {
		t.Fatal("errors.As on wrapped custom error failed")
	}
	joined := errors.Join(base, other)
	if !errors.Is(joined, base) || !errors.Is(joined, other) {
		t.Fatal("errors.Join failed")
	}
}
