package slog_test

import (
	"bytes"
	"log/slog"
	"strings"
	"testing"
)

func TestSlogTextAndJSON(t *testing.T) {
	var buf bytes.Buffer
	l := slog.New(slog.NewTextHandler(&buf, &slog.HandlerOptions{Level: slog.LevelDebug}))
	l.Info("boot", slog.String("compiler", "gantry"), slog.Int("phase", 4))
	out := buf.String()
	if !strings.Contains(out, "msg=boot") || !strings.Contains(out, "compiler=gantry") || !strings.Contains(out, "phase=4") {
		t.Fatalf("unexpected text slog: %q", out)
	}

	buf.Reset()
	jl := slog.New(slog.NewJSONHandler(&buf, nil))
	jl.Warn("check", "ok", true)
	jout := buf.String()
	if !strings.Contains(jout, `"msg":"check"`) || !strings.Contains(jout, `"ok":true`) {
		t.Fatalf("unexpected json slog: %q", jout)
	}
}
