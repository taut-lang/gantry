package json_compat_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"reflect"
	"strings"
	"testing"
)

type customTok struct {
	V string
}

func (c customTok) MarshalJSON() ([]byte, error) {
	return []byte(`"tok:` + c.V + `"`), nil
}

func (c *customTok) UnmarshalJSON(data []byte) error {
	var s string
	if err := json.Unmarshal(data, &s); err != nil {
		return err
	}
	c.V = s
	return nil
}

func TestMarshalUnmarshalTagsAndBase64(t *testing.T) {
	type Item struct {
		ID    int    `json:"id"`
		Name  string `json:"name,omitempty"`
		Skip  string `json:"-"`
		Count int    `json:"count,string"`
		Raw   []byte `json:"raw"`
	}
	in := Item{ID: 7, Name: "gantry", Skip: "secret", Count: 42, Raw: []byte{13}}
	b, err := json.Marshal(in)
	if err != nil {
		t.Fatalf("Marshal failed: %v", err)
	}
	s := string(b)
	if !strings.Contains(s, `"count":"42"`) || !strings.Contains(s, `"raw":"DQ=="`) || strings.Contains(s, "secret") {
		t.Fatalf("unexpected JSON: %s", s)
	}
	var out struct {
		ID   int    `json:"id"`
		Name string `json:"name"`
		Raw  []byte `json:"raw"`
	}
	if err := json.Unmarshal(b, &out); err != nil {
		t.Fatalf("Unmarshal failed: %v", err)
	}
	if out.ID != 7 || out.Name != "gantry" || !reflect.DeepEqual(out.Raw, []byte{13}) {
		t.Fatalf("mismatch: %+v", out)
	}
}

func TestEncoderDecoderErrorsAndCustom(t *testing.T) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode("<a>"); err != nil || !strings.Contains(buf.String(), "<a>") {
		t.Fatalf("Encode html: %q %v", buf.String(), err)
	}
	dec := json.NewDecoder(strings.NewReader(`[1, 2]`))
	tok, err := dec.Token()
	if err != nil || tok != json.Delim('[') {
		t.Fatalf("Token '[': %v %v", tok, err)
	}
	if !dec.More() {
		t.Fatal("expected More() == true")
	}
	if !json.Valid([]byte(`{"ok":true}`)) || json.Valid([]byte(`{bad}`)) {
		t.Fatal("Valid mismatch")
	}
	var invErr *json.InvalidUnmarshalError
	var nilTarget any
	if err := json.Unmarshal([]byte("null"), nilTarget); !errors.As(err, &invErr) {
		t.Fatalf("expected InvalidUnmarshalError, got %v", err)
	}
	ct := customTok{V: "hi"}
	cb, err := json.Marshal(ct)
	if err != nil || string(cb) != `"tok:hi"` {
		t.Fatalf("custom MarshalJSON: %q %v", string(cb), err)
	}
	var ct2 customTok
	if err := json.Unmarshal([]byte(`"ok"`), &ct2); err != nil || ct2.V != "ok" {
		t.Fatalf("custom UnmarshalJSON: %+v %v", ct2, err)
	}
}
