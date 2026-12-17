package xml_test

import (
	"encoding/xml"
	"testing"
)

type book struct {
	XMLName xml.Name `xml:"book"`
	ID      int      `xml:"id,attr"`
	Title   string   `xml:"title"`
}

func TestXMLRoundTrip(t *testing.T) {
	in := book{ID: 7, Title: "Gantry & Go"}
	data, err := xml.Marshal(in)
	if err != nil {
		t.Fatalf("Marshal: %v", err)
	}
	var out book
	if err := xml.Unmarshal(data, &out); err != nil {
		t.Fatalf("Unmarshal: %v", err)
	}
	if out.ID != 7 || out.Title != "Gantry & Go" {
		t.Fatalf("mismatch: %+v", out)
	}
}
