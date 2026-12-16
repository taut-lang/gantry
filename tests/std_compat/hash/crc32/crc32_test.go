package crc32_test

import (
	"hash/crc32"
	"testing"
)

func TestCRC32Core(t *testing.T) {
	// Standard IEEE CRC-32 check value for "123456789" is 0xcbf43926
	got := crc32.ChecksumIEEE([]byte("123456789"))
	if got != 0xcbf43926 {
		t.Fatalf("ChecksumIEEE = %#x, want 0xcbf43926", got)
	}
	castTbl := crc32.MakeTable(crc32.Castagnoli)
	gotC := crc32.Checksum([]byte("123456789"), castTbl)
	if gotC != 0xe3069283 {
		t.Fatalf("Castagnoli = %#x, want 0xe3069283", gotC)
	}
	h := crc32.NewIEEE()
	_, _ = h.Write([]byte("1234"))
	_, _ = h.Write([]byte("56789"))
	if h.Sum32() != 0xcbf43926 {
		t.Fatalf("streaming Sum32 = %#x", h.Sum32())
	}
}
