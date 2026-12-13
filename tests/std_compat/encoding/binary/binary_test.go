package binary_compat_test

import (
	"bytes"
	"encoding/binary"
	"testing"
)

type packetHdr struct {
	Magic   uint32
	Version uint16
	Flags   uint16
	Seq     int64
}

func TestEndianAndVarints(t *testing.T) {
	var b [8]byte
	binary.BigEndian.PutUint64(b[:], 0x0102030405060708)
	if got := binary.BigEndian.Uint64(b[:]); got != 0x0102030405060708 {
		t.Fatalf("BigEndian got %x", got)
	}
	binary.LittleEndian.PutUint32(b[:4], 0xdeadbeef)
	if got := binary.LittleEndian.Uint32(b[:4]); got != 0xdeadbeef {
		t.Fatalf("LittleEndian got %x", got)
	}
	var vb [16]byte
	n := binary.PutVarint(vb[:], -123456)
	v, m := binary.Varint(vb[:n])
	if v != -123456 || m != n {
		t.Fatalf("Varint got (%d, %d) want (-123456, %d)", v, m, n)
	}
	nu := binary.PutUvarint(vb[:], 987654321)
	vu, mu := binary.Uvarint(vb[:nu])
	if vu != 987654321 || mu != nu {
		t.Fatalf("Uvarint got (%d, %d) want (987654321, %d)", vu, mu, nu)
	}
}

func TestReadWriteStruct(t *testing.T) {
	in := packetHdr{Magic: 0x504c4d42, Version: 6, Flags: 0x00ff, Seq: 424242}
	if sz := binary.Size(in); sz != 16 {
		t.Fatalf("binary.Size got %d want 16", sz)
	}
	var buf bytes.Buffer
	if err := binary.Write(&buf, binary.LittleEndian, in); err != nil {
		t.Fatalf("binary.Write: %v", err)
	}
	var out packetHdr
	if err := binary.Read(&buf, binary.LittleEndian, &out); err != nil {
		t.Fatalf("binary.Read: %v", err)
	}
	if out != in {
		t.Fatalf("roundtrip mismatch: got %v want %v", out, in)
	}
}
