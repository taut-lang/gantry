package exec_test

import (
	"os/exec"
	"strings"
	"testing"
)

func TestExecCommandOutput(t *testing.T) {
	out, err := exec.Command("/bin/echo", "gantry-exec-ok").Output()
	if err != nil {
		t.Fatalf("Command Output: %v", err)
	}
	if strings.TrimSpace(string(out)) != "gantry-exec-ok" {
		t.Fatalf("unexpected output: %q", string(out))
	}
}
