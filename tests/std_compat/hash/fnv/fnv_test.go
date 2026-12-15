package fnv_test

import (
	"hash/fnv"
	"testing"
)

func TestFNVCore(t *testing.T) {
	h32 := fnv.New32a()
	_, _ = h32.Write([]byte("foobar"))
	if h32.Sum32() != 0xbf9cf968 {
		t.Fatalf("FNV-1a 32(foobar) = %#x, want 0xbf9cf968", h32.Sum32())
	}
	h64 := fnv.New64a()
	_, _ = h64.Write([]byte("foobar"))
	if h64.Sum64() != 0x85944171f73967e8 {
		t.Fatalf("FNV-1a 64(foobar) = %#x, want 0x85944171f73967e8", h64.Sum64())
	}
	h64.Reset()
	_, _ = h64.Write([]byte("foo"))
	_, _ = h64.Write([]byte("bar"))
	if h64.Sum64() != 0x85944171f73967e8 {
		t.Fatal("FNV-1a 64 streaming mismatch after Reset")
	}
}
