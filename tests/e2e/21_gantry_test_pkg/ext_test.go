package mathutil_test

import (
	"testing"

	mathutil "github.com/taut-lang/gantry/tests/e2e/21_gantry_test_pkg"
)

func TestExternalPackageImport(t *testing.T) {
	if got := mathutil.Add(100, 23); got != 123 {
		t.Errorf("Add(100, 23) = %d, want 123", got)
	}
	if got := mathutil.Mul(11, 11); got != 121 {
		t.Fatalf("Mul(11, 11) = %d, want 121", got)
	}
	if !testing.Testing() {
		t.Fatal("testing.Testing() must be true")
	}
}
