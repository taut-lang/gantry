package asn1_test

import (
	"encoding/asn1"
	"testing"
)

type sampleRecord struct {
	Version int
	Name    string
	OID     asn1.ObjectIdentifier
}

func TestASN1RoundTrip(t *testing.T) {
	in := sampleRecord{
		Version: 3,
		Name:    "gantry",
		OID:     asn1.ObjectIdentifier{1, 2, 840, 113549},
	}
	der, err := asn1.Marshal(in)
	if err != nil {
		t.Fatalf("Marshal: %v", err)
	}
	var out sampleRecord
	rest, err := asn1.Unmarshal(der, &out)
	if err != nil {
		t.Fatalf("Unmarshal: %v", err)
	}
	if len(rest) != 0 || out.Version != in.Version || out.Name != in.Name || !out.OID.Equal(in.OID) {
		t.Fatalf("roundtrip mismatch: out=%+v rest=%d", out, len(rest))
	}
}
