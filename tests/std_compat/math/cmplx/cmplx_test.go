package cmplx_test

import (
	"math"
	"math/cmplx"
	"testing"
)

func TestCmplxCoreAndSmithDivision(t *testing.T) {
	if got := cmplx.Abs(3 + 4i); math.Abs(got-5.0) > 1e-12 {
		t.Fatalf("Abs(3+4i) = %v, want 5", got)
	}
	if got := cmplx.Conj(3 + 4i); got != 3-4i {
		t.Fatalf("Conj = %v", got)
	}
	// Smith's Algorithm 116 + C99 G.5.1 boundary cases (overflow & Inf denominator)
	qInf := complex(1, 2) / complex(math.Inf(1), math.NaN())
	if real(qInf) != 0 || imag(qInf) != 0 {
		t.Fatalf("(1+2i)/(Inf+NaNi) = %v, want 0+0i", qInf)
	}
	qMax := complex(1, 0) / complex(math.MaxFloat64, math.MaxFloat64)
	if math.IsNaN(real(qMax)) || math.IsNaN(imag(qMax)) {
		t.Fatalf("1/(MaxFloat64+MaxFloat64i) overflowed to NaN: %v", qMax)
	}
	q32 := complex64(complex(1, 0)) / complex64(complex(math.MaxFloat32, math.MaxFloat32))
	if math.IsNaN(float64(real(q32))) || math.IsNaN(float64(imag(q32))) {
		t.Fatalf("complex64 max-denom overflowed to NaN: %v", q32)
	}
}
