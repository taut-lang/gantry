package netip_test

import (
	"net/netip"
	"testing"
)

func TestNetIPAddrAndPrefix(t *testing.T) {
	a := netip.MustParseAddr("192.168.1.42")
	if !a.Is4() || a.String() != "192.168.1.42" {
		t.Fatalf("unexpected addr: %v", a)
	}
	p := netip.MustParsePrefix("192.168.1.0/24")
	if !p.Contains(a) || p.Contains(netip.MustParseAddr("10.0.0.1")) {
		t.Fatalf("prefix contains mismatch for %v", p)
	}
	ap := netip.MustParseAddrPort("[::1]:8080")
	if !ap.Addr().Is6() || ap.Port() != 8080 {
		t.Fatalf("unexpected AddrPort: %v", ap)
	}
}
