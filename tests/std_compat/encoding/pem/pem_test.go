package pem_test

import (
	"bytes"
	"encoding/pem"
	"testing"
)

func TestPEMRoundTrip(t *testing.T) {
	orig := &pem.Block{
		Type: "GANTRY TEST",
		Headers: map[string]string{
			"Version": "M12",
		},
		Bytes: []byte("hello-pem-block-payload-0123456789"),
	}
	encoded := pem.EncodeToMemory(orig)
	blk, rest := pem.Decode(encoded)
	if blk == nil || len(rest) != 0 {
		t.Fatalf("Decode failed: blk=%v rest=%d", blk, len(rest))
	}
	if blk.Type != orig.Type || blk.Headers["Version"] != "M12" || !bytes.Equal(blk.Bytes, orig.Bytes) {
		t.Fatalf("decoded mismatch: %+v", blk)
	}
}
