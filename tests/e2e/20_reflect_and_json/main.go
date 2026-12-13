package main

import (
	"encoding/json"
	"reflect"
)

type Meta struct {
	Version int `json:"ver"`
}

type Address struct {
	City string `json:"city"`
	Zip  int    `json:"zip,omitempty"`
}

type User struct {
	Meta
	ID       int            `json:"id"`
	Name     string         `json:"user_name"`
	Active   bool           `json:"active"`
	Score    float64        `json:"score"`
	Note     string         `json:"note,omitempty"`
	Secret   string         `json:"-"`
	Addr     Address        `json:"addr"`
	Tags     []string       `json:"tags"`
	Metrics  map[string]int `json:"metrics"`
	unexp    int
}

func main() {
	// =========================================================================
	// 1. `reflect.TypeOf` & `reflect.ValueOf` Introspection
	// =========================================================================
	u := User{
		Meta:    Meta{Version: 4},
		ID:      42,
		Name:    "Alice \"Gantry\"",
		Active:  true,
		Score:   98.5,
		Note:    "",
		Secret:  "top-secret",
		Addr:    Address{City: "Zurich", Zip: 8001},
		Tags:    []string{"go", "taut", "kova"},
		Metrics: map[string]int{"zeta": 3, "mid": 2, "beta": 4, "alpha": 1},
		unexp:   999,
	}

	rt := reflect.TypeOf(u)
	if rt.Kind() != reflect.Struct {
		panic("expected reflect.Struct")
	}
	if rt.Name() != "User" {
		panic("expected type name User")
	}
	if rt.NumField() != 11 {
		panic("expected 11 fields on User")
	}
	fName, ok := rt.FieldByName("Name")
	if !ok || fName.Name != "Name" {
		panic("FieldByName(Name) failed")
	}
	if fName.Tag.Get("json") != "user_name" {
		panic("Tag.Get(json) mismatch")
	}
	fNote, ok2 := rt.FieldByName("Note")
	if !ok2 || fNote.Tag.Get("json") != "note,omitempty" {
		panic("FieldByName(Note) tag mismatch")
	}
	tagVal, hasTag := fNote.Tag.Lookup("json")
	if !hasTag || tagVal != "note,omitempty" {
		panic("Tag.Lookup(json) mismatch")
	}

	rv := reflect.ValueOf(u)
	if rv.Kind() != reflect.Struct || rv.NumField() != 11 {
		panic("ValueOf(u) kind/numfield mismatch")
	}
	if rv.FieldByName("ID").Int() != 42 {
		panic("ValueOf ID mismatch")
	}
	if rv.FieldByName("Name").String() != "Alice \"Gantry\"" {
		panic("ValueOf Name mismatch")
	}
	if !rv.FieldByName("Active").Bool() {
		panic("ValueOf Active mismatch")
	}
	if rv.FieldByName("Score").Float() != 98.5 {
		panic("ValueOf Score mismatch")
	}

	// Slice & Map reflection + Interface() round-trip
	rvTags := rv.FieldByName("Tags")
	if rvTags.Kind() != reflect.Slice || rvTags.Len() != 3 {
		panic("Tags slice reflect mismatch")
	}
	if rvTags.Index(1).String() != "taut" {
		panic("Tags.Index(1) mismatch")
	}
	rvMetrics := rv.FieldByName("Metrics")
	if rvMetrics.Kind() != reflect.Map || rvMetrics.Len() != 4 {
		panic("Metrics map reflect mismatch")
	}
	if rvMetrics.MapIndex(reflect.ValueOf("alpha")).Int() != 1 {
		panic("Metrics MapIndex(alpha) mismatch")
	}
	boxedID := rv.FieldByName("ID").Interface()
	if idVal, okID := boxedID.(int); !okID || idVal != 42 {
		panic("Value.Interface() type assert failed")
	}

	// Pointer Elem() reflection
	pRT := reflect.TypeOf(&u)
	if pRT.Kind() != reflect.Pointer || pRT.Elem().Name() != "User" {
		panic("Pointer Elem() reflection failed")
	}
	pRV := reflect.ValueOf(&u)
	if pRV.IsNil() || pRV.Elem().FieldByName("ID").Int() != 42 {
		panic("Pointer Value.Elem() failed")
	}

	// =========================================================================
	// 2. `encoding/json` Marshal (tags, omitempty, "-", embedded, sorted maps!)
	// =========================================================================
	raw, err := json.Marshal(u)
	if err != nil {
		panic("json.Marshal failed")
	}
	gotJSON := string(raw)
	expectedJSON := `{"ver":4,"id":42,"user_name":"Alice \"Gantry\"","active":true,"score":98.5,"addr":{"city":"Zurich","zip":8001},"tags":["go","taut","kova"],"metrics":{"alpha":1,"beta":4,"mid":2,"zeta":3}}`
	if gotJSON != expectedJSON {
		println("GOT :", gotJSON)
		println("WANT:", expectedJSON)
		panic("json.Marshal output mismatch")
	}

	// =========================================================================
	// 3. `encoding/json` Unmarshal Round-Trip + Unknown Field Skip + Error Check
	// =========================================================================
	var out User
	if err2 := json.Unmarshal(raw, &out); err2 != nil {
		panic("json.Unmarshal round-trip failed")
	}
	if out.Version != 4 || out.ID != 42 || out.Name != "Alice \"Gantry\"" || !out.Active || out.Score != 98.5 {
		panic("json.Unmarshal scalar fields mismatch")
	}
	if out.Secret != "" || out.Note != "" {
		panic("json.Unmarshal skipped/omitted fields should stay empty")
	}
	if out.Addr.City != "Zurich" || out.Addr.Zip != 8001 {
		panic("json.Unmarshal nested struct mismatch")
	}
	if len(out.Tags) != 3 || out.Tags[0] != "go" || out.Tags[2] != "kova" {
		panic("json.Unmarshal slice mismatch")
	}
	if len(out.Metrics) != 4 || out.Metrics["alpha"] != 1 || out.Metrics["beta"] != 4 || out.Metrics["mid"] != 2 || out.Metrics["zeta"] != 3 {
		panic("json.Unmarshal map mismatch")
	}

	// Test unknown field skipping + case-insensitive matching
	extra := []byte(`{"id":7,"user_name":"Bob","unknown_obj":{"a":[1,2,true,null]},"ACTIVE":true,"note":"hi"}`)
	var out2 User
	if err3 := json.Unmarshal(extra, &out2); err3 != nil {
		panic("json.Unmarshal with unknown fields failed")
	}
	if out2.ID != 7 || out2.Name != "Bob" || !out2.Active || out2.Note != "hi" {
		panic("json.Unmarshal extra/case-fold mismatch")
	}

	// Test malformed JSON error return
	var bad User
	badErr := json.Unmarshal([]byte(`{"id": 123, "broken":`), &bad)
	if badErr == nil {
		panic("expected non-nil error for malformed JSON")
	}

	// Test non-pointer target error return
	var nonPtr any = bad
	nonPtrErr := json.Unmarshal([]byte(`{"id":1}`), nonPtr)
	if nonPtrErr == nil {
		panic("expected non-nil error for non-pointer target")
	}

	println("PASS 20_reflect_and_json:", rt.Name(), rt.NumField(), out.Version, out.ID, out.Addr.City, len(out.Tags), out.Metrics["zeta"], out2.Note)
}
