package json

import "reflect"
{{IO_IMPORT}}import "encoding/json/jsontext"

type Marshaler interface { MarshalJSON() ([]byte, error) }
type Unmarshaler interface { UnmarshalJSON([]byte) error }
type textMarshaler interface { MarshalText() ([]byte, error) }
type textUnmarshaler interface { UnmarshalText([]byte) error }
type Token = any
type Delim rune
func (d Delim) String() string { return string(d) }

type Options = jsontext.Options
func DefaultOptionsV1() Options { return nil }

type Number string
func (n Number) String() string { return string(n) }
func (n Number) Int64() (int64, error) {
	s := string(n)
	if len(s) == 0 { return 0, &SyntaxError{msg: "invalid number", Offset: 1} }
	i, neg := 0, false
	if s[0] == '-' { neg = true; i = 1 }
	if i >= len(s) { return 0, &SyntaxError{msg: "invalid number", Offset: 1} }
	var acc int64
	for ; i < len(s); i++ {
		c := s[i]
		if c < '0' || c > '9' { return 0, &SyntaxError{msg: "invalid int", Offset: int64(i + 1)} }
		acc = acc*10 + int64(c-'0')
	}
	if neg { acc = -acc }
	return acc, nil
}
func (n Number) Float64() (float64, error) {
	s := string(n)
	var out float64
	if err := Unmarshal([]byte(s), &out); err != nil { return 0, err }
	return out, nil
}
func (n Number) MarshalJSONTo(enc *jsontext.Encoder) error {
	s := string(n)
	if s == "" { s = "0" }
	return enc.WriteValue([]byte(s))
}
func (n *Number) UnmarshalJSONFrom(dec *jsontext.Decoder) error {
	v, err := dec.ReadValue()
	if err != nil { return err }
	*n = Number(string(v))
	return nil
}

type RawMessage []byte
func (m RawMessage) MarshalJSON() ([]byte, error) {
	if m == nil { return []byte("null"), nil }
	return m, nil
}
func (m *RawMessage) UnmarshalJSON(data []byte) error {
	if m == nil { return &InvalidUnmarshalError{} }
	*m = append((*m)[0:0], data...)
	return nil
}

type InvalidUnmarshalError struct { Type reflect.Type }
func (e *InvalidUnmarshalError) Error() string {
	if e.Type == nil { return "json: Unmarshal(nil)" }
	return "json: Unmarshal(non-pointer " + e.Type.String() + ")"
}
type SyntaxError struct { msg string; Offset int64 }
func (e *SyntaxError) Error() string { return e.msg }
type UnmarshalTypeError struct {
	Value string; Type reflect.Type; Offset int64; Struct string; Field string; Err error
}
func (e *UnmarshalTypeError) Error() string {
	return "json: cannot unmarshal " + e.Value + " into Go value"
}
func (e *UnmarshalTypeError) Unwrap() error { return e.Err }
type UnsupportedTypeError struct { Type reflect.Type }
func (e *UnsupportedTypeError) Error() string { return "json: unsupported type" }
type UnsupportedValueError struct { Value reflect.Value; Str string }
func (e *UnsupportedValueError) Error() string { return "json: unsupported value: " + e.Str }
type MarshalerError struct { Type reflect.Type; Err error; sourceFunc string }
func (e *MarshalerError) Error() string {
	if e.Err != nil { return "json: error calling MarshalJSON: " + e.Err.Error() }
	return "json: error calling MarshalJSON"
}
func (e *MarshalerError) Unwrap() error { return e.Err }
type InvalidUTF8Error struct { S string }
func (e *InvalidUTF8Error) Error() string { return "json: invalid UTF-8 in string: " + e.S }
type UnmarshalFieldError struct { Key string; Type reflect.Type; Field reflect.StructField }
func (e *UnmarshalFieldError) Error() string { return "json: cannot unmarshal object key " + e.Key }

func parseJsonFieldTag(sf reflect.StructField) (string, bool, bool) {
	tag := sf.Tag.Get("json")
	if tag == "-" { return "", false, true }
	name := sf.Name
	omitempty := false
	if tag != "" {
		comma := -1
		for i := 0; i < len(tag); i++ {
			if tag[i] == ',' { comma = i; break }
		}
		if comma >= 0 {
			if comma > 0 { name = tag[:comma] }
			rest := tag[comma+1:]
			if rest == "omitempty" || rest == "omitzero" { omitempty = true }
		} else {
			name = tag
		}
	}
	return name, omitempty, false
}

func jsonEqFoldASCII(a, b string) bool {
	if len(a) != len(b) { return false }
	for i := 0; i < len(a); i++ {
		ca, cb := a[i], b[i]
		if ca >= 'A' && ca <= 'Z' { ca += 32 }
		if cb >= 'A' && cb <= 'Z' { cb += 32 }
		if ca != cb { return false }
	}
	return true
}

func marshalStructCustom(v any, escHTML int) ([]byte, error) {
	rv := reflect.ValueOf(v)
	if rv.Kind() == reflect.Pointer {
		if rv.IsNil() { return []byte("null"), nil }
		rv = rv.Elem()
	}
	rt := rv.Type()
	out := []byte{'{'}
	first := true
	for i := 0; i < rt.NumField(); i++ {
		sf := rt.Field(i)
		if !sf.IsExported() { continue }
		fname, omitempty, skip := parseJsonFieldTag(sf)
		if skip { continue }
		fv := rv.Field(i)
		if omitempty && fv.IsZero() { continue }
		fb, err := marshalWithEsc(fv.Interface(), escHTML)
		if err != nil { return nil, err }
		if !first { out = append(out, ',') }
		first = false
		kb, _, _ := gantryJsonRt.MarshalEx(fname, escHTML)
		out = append(out, kb...)
		out = append(out, ':')
		out = append(out, fb...)
	}
	out = append(out, '}')
	return out, nil
}

func unmarshalStructCustom(data []byte, v any, flags int) error {
	rv := reflect.ValueOf(v)
	if rv.Kind() != reflect.Pointer || rv.IsNil() { return &InvalidUnmarshalError{Type: reflect.TypeOf(v)} }
	rv = rv.Elem()
	pos := 0
	for pos < len(data) && (data[pos] == ' ' || data[pos] == '\t' || data[pos] == '\n' || data[pos] == '\r') { pos++ }
	if pos >= len(data) { return &SyntaxError{msg: "unexpected end of JSON input", Offset: int64(pos)} }
	if data[pos] == 'n' { return nil }
	if data[pos] != '{' { return &UnmarshalTypeError{Value: "value", Type: rv.Type(), Offset: int64(pos)} }
	pos++
	rt := rv.Type()
	for {
		for pos < len(data) && (data[pos] == ' ' || data[pos] == '\t' || data[pos] == '\n' || data[pos] == '\r') { pos++ }
		if pos >= len(data) { return &SyntaxError{msg: "unexpected end of JSON input", Offset: int64(pos)} }
		if data[pos] == '}' { return nil }
		kend := gantryJsonRt.ScanOne(data, pos)
		if kend < 0 { return &SyntaxError{msg: "invalid character in JSON", Offset: int64(pos + 1)} }
		var key string
		if err := unmarshalWithOpts(data[pos:kend], &key, 0); err != nil { return err }
		pos = kend
		for pos < len(data) && (data[pos] == ' ' || data[pos] == '\t' || data[pos] == '\n' || data[pos] == '\r') { pos++ }
		if pos >= len(data) || data[pos] != ':' { return &SyntaxError{msg: "expected ':'", Offset: int64(pos + 1)} }
		pos++
		for pos < len(data) && (data[pos] == ' ' || data[pos] == '\t' || data[pos] == '\n' || data[pos] == '\r') { pos++ }
		vend := gantryJsonRt.ScanOne(data, pos)
		if vend < 0 { return &SyntaxError{msg: "invalid value in JSON", Offset: int64(pos + 1)} }
		rawVal := data[pos:vend]
		pos = vend
		matchIdx := -1
		for fi := 0; fi < rt.NumField(); fi++ {
			sf := rt.Field(fi)
			if !sf.IsExported() { continue }
			fname, _, skip := parseJsonFieldTag(sf)
			if skip { continue }
			if fname == key { matchIdx = fi; break }
			if matchIdx < 0 && jsonEqFoldASCII(fname, key) { matchIdx = fi }
		}
		if matchIdx >= 0 {
			fv := rv.Field(matchIdx)
			if err := unmarshalWithOpts(rawVal, fv.Addr().Interface(), flags); err != nil { return err }
		} else if (flags & 1) != 0 {
			return &SyntaxError{msg: "json: unknown field", Offset: int64(pos)}
		}
		for pos < len(data) && (data[pos] == ' ' || data[pos] == '\t' || data[pos] == '\n' || data[pos] == '\r') { pos++ }
		if pos < len(data) && data[pos] == ',' { pos++ }
	}
}

func marshalWithEsc(v any, escHTML int) ([]byte, error) {
	if v != nil {
		if m, ok := v.(Marshaler); ok {
			b, err := m.MarshalJSON()
			if err != nil {
				return nil, &MarshalerError{Type: reflect.TypeOf(v), Err: err, sourceFunc: "MarshalJSON"}
			}
			return b, nil
		}
		if tm, ok := v.(textMarshaler); ok {
			tb, err := tm.MarshalText()
			if err != nil {
				return nil, &MarshalerError{Type: reflect.TypeOf(v), Err: err, sourceFunc: "MarshalText"}
			}
			b, _, _ := gantryJsonRt.MarshalEx(string(tb), escHTML)
			return b, nil
		}
		if num, ok := v.(Number); ok {
			s := string(num)
			if s == "" { s = "0" }
			return []byte(s), nil
		}
		if gantryJsonRt.HasStructCustom(v, (*Marshaler)(nil), (*textMarshaler)(nil)) != 0 {
			return marshalStructCustom(v, escHTML)
		}
	}
	b, ec, etag := gantryJsonRt.MarshalEx(v, escHTML)
	if ec == 1 {
		return nil, &UnsupportedTypeError{Type: gantryJsonRt.TypeByTag(etag)}
	}
	if ec == 2 {
		return nil, &UnsupportedValueError{Value: reflect.ValueOf(v), Str: "NaN/Inf"}
	}
	return b, nil
}

func Marshal(v any) ([]byte, error) {
	return marshalWithEsc(v, 1)
}

func MarshalIndent(v any, prefix, indent string) ([]byte, error) {
	b, err := Marshal(v)
	if err != nil { return nil, err }
	return indentBytes(b, prefix, indent)
}

func unmarshalWithOpts(data []byte, v any, flags int) error {
	if v == nil { return &InvalidUnmarshalError{Type: nil} }
	if u, ok := v.(Unmarshaler); ok {
		return u.UnmarshalJSON(data)
	}
	if tu, ok := v.(textUnmarshaler); ok {
		var s string
		if err := unmarshalWithOpts(data, &s, 0); err != nil { return err }
		return tu.UnmarshalText([]byte(s))
	}
	if gantryJsonRt.HasStructCustom(v, (*Unmarshaler)(nil), (*textUnmarshaler)(nil)) != 0 {
		return unmarshalStructCustom(data, v, flags)
	}
	slTag := gantryJsonRt.TypeTag([]any(nil))
	mpTag := gantryJsonRt.TypeTag(map[string]any(nil))
	numTag := gantryJsonRt.TypeTag(Number(""))
	ec, eoff, etag := gantryJsonRt.UnmarshalEx(data, v, flags, slTag, mpTag, numTag)
	if ec == 0 { return nil }
	if ec == 1 { return &InvalidUnmarshalError{Type: gantryJsonRt.TypeByTag(etag)} }
	if ec == 2 { return &SyntaxError{msg: "invalid character in JSON", Offset: eoff} }
	if ec == 3 {
		valKind := "value"
		i := 0
		for i < len(data) && (data[i] == ' ' || data[i] == '\t' || data[i] == '\n' || data[i] == '\r') { i++ }
		if i < len(data) {
			switch data[i] {
			case '"': valKind = "string"
			case '{': valKind = "object"
			case '[': valKind = "array"
			case 't', 'f': valKind = "bool"
			default: valKind = "number"
			}
		}
		return &UnmarshalTypeError{Value: valKind, Type: gantryJsonRt.TypeByTag(etag), Offset: eoff}
	}
	if ec == 4 { return &SyntaxError{msg: "json: unknown field", Offset: eoff} }
	return &SyntaxError{msg: "json: invalid input", Offset: eoff}
}

func Unmarshal(data []byte, v any) error {
	return unmarshalWithOpts(data, v, 0)
}

type byteWriter interface { Write([]byte) (int, error) }

func Valid(data []byte) bool {
	if len(data) == 0 { return false }
	end := gantryJsonRt.ScanOne(data, 0)
	if end < 0 { return false }
	for end < len(data) {
		c := data[end]
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' { end++ } else { return false }
	}
	return true
}

func Compact(dst byteWriter, src []byte) error {
	if !Valid(src) { return &SyntaxError{msg: "invalid JSON", Offset: 1} }
	var out []byte
	inStr, esc := false, false
	for i := 0; i < len(src); i++ {
		c := src[i]
		if inStr {
			out = append(out, c)
			if esc { esc = false } else if c == '\\' { esc = true } else if c == '"' { inStr = false }
		} else {
			if c == ' ' || c == '\t' || c == '\n' || c == '\r' { continue }
			if c == '"' { inStr = true }
			out = append(out, c)
		}
	}
	_, err := dst.Write(out)
	return err
}

func appendIndent(out []byte, prefix, indent string, depth int) []byte {
	out = append(out, '\n')
	out = append(out, prefix...)
	for i := 0; i < depth; i++ { out = append(out, indent...) }
	return out
}

func indentBytes(src []byte, prefix, indent string) ([]byte, error) {
	if !Valid(src) { return nil, &SyntaxError{msg: "invalid JSON", Offset: 1} }
	var out []byte
	depth := 0
	inStr, esc := false, false
	for i := 0; i < len(src); i++ {
		c := src[i]
		if inStr {
			out = append(out, c)
			if esc { esc = false } else if c == '\\' { esc = true } else if c == '"' { inStr = false }
			continue
		}
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' { continue }
		switch c {
		case '"':
			inStr = true
			out = append(out, c)
		case '{', '[':
			out = append(out, c)
			j := i + 1
			for j < len(src) && (src[j] == ' ' || src[j] == '\t' || src[j] == '\n' || src[j] == '\r') { j++ }
			if j < len(src) && ((c == '{' && src[j] == '}') || (c == '[' && src[j] == ']')) {
				out = append(out, src[j])
				i = j
			} else {
				depth++
				out = appendIndent(out, prefix, indent, depth)
			}
		case '}', ']':
			depth--
			out = appendIndent(out, prefix, indent, depth)
			out = append(out, c)
		case ',':
			out = append(out, c)
			out = appendIndent(out, prefix, indent, depth)
		case ':':
			out = append(out, ':', ' ')
		default:
			out = append(out, c)
		}
	}
	return out, nil
}

func Indent(dst byteWriter, src []byte, prefix, indent string) error {
	out, err := indentBytes(src, prefix, indent)
	if err != nil { return err }
	_, err = dst.Write(out)
	return err
}

func HTMLEscape(dst byteWriter, src []byte) {
	var out []byte
	for i := 0; i < len(src); i++ {
		c := src[i]
		if c == '<' { out = append(out, "\\u003c"...) } else if c == '>' { out = append(out, "\\u003e"...) } else if c == '&' { out = append(out, "\\u0026"...) } else { out = append(out, c) }
	}
	_, _ = dst.Write(out)
}

type Encoder struct {
	w {{IO_WRITER}}
	escapeHTML bool
	indentPrefix string
	indentValue string
}
func NewEncoder(w {{IO_WRITER}}) *Encoder { return &Encoder{w: w, escapeHTML: true} }
func (enc *Encoder) SetEscapeHTML(on bool) { enc.escapeHTML = on }
func (enc *Encoder) SetIndent(prefix, indent string) { enc.indentPrefix = prefix; enc.indentValue = indent }
func (enc *Encoder) Encode(v any) error {
	esc := 0
	if enc.escapeHTML { esc = 1 }
	b, err := marshalWithEsc(v, esc)
	if err != nil { return err }
	if enc.indentPrefix != "" || enc.indentValue != "" {
		b, err = indentBytes(b, enc.indentPrefix, enc.indentValue)
		if err != nil { return err }
	}
	b = append(b, '\n')
	_, err = enc.w.Write(b)
	return err
}

{{IO_READER_DEFS}}type sliceReader struct { b []byte; off int }
func (sr *sliceReader) Read(p []byte) (int, error) {
	if sr.off >= len(sr.b) { return 0, {{IO_EOF}} }
	n := copy(p, sr.b[sr.off:])
	sr.off += n
	return n, nil
}
type Decoder struct {
	r {{IO_READER}}; buf []byte; pos int; loaded bool; disallowUnknown bool; useNumber bool
}
func NewDecoder(r {{IO_READER}}) *Decoder { return &Decoder{r: r} }
func (dec *Decoder) DisallowUnknownFields() { dec.disallowUnknown = true }
func (dec *Decoder) UseNumber() { dec.useNumber = true }
func (dec *Decoder) InputOffset() int64 { return int64(dec.pos) }
func (dec *Decoder) readMore() error {
	if dec.loaded || dec.r == nil {
		dec.loaded = true
		return {{IO_EOF}}
	}
	cur := len(dec.buf)
	chunk := 8192
	if cur >= 32768 {
		chunk = 65536
	}
	if cap(dec.buf)-cur < chunk {
		ncap := cap(dec.buf) * 2
		if ncap < cur+chunk {
			ncap = cur + chunk
		}
		nb := make([]byte, cur, ncap)
		copy(nb, dec.buf)
		dec.buf = nb
	}
	n, err := dec.r.Read(dec.buf[cur:cap(dec.buf)])
	if n > 0 {
		dec.buf = dec.buf[:cur+n]
	}
	if err != nil {
		dec.loaded = true
	}
	return err
}
func (dec *Decoder) ensureLoaded() {
	if dec.loaded { return }
	for !dec.loaded {
		if dec.readMore() != nil { break }
	}
}
func (dec *Decoder) Buffered() {{IO_READER}} {
	return &sliceReader{b: dec.buf[dec.pos:]}
}
func (dec *Decoder) skipDelimWS() {
	for dec.pos < len(dec.buf) {
		c := dec.buf[dec.pos]
		if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == ',' || c == ':' { dec.pos++ } else { break }
	}
}
func (dec *Decoder) More() bool {
	for {
		p := dec.pos
		for p < len(dec.buf) {
			c := dec.buf[p]
			if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == ',' || c == ':' { p++ } else { break }
		}
		if p < len(dec.buf) {
			c := dec.buf[p]
			return c != ']' && c != '}'
		}
		if dec.loaded { return false }
		_ = dec.readMore()
	}
}
func (dec *Decoder) Decode(v any) error {
	// Skip leading whitespace / delimiters until the first byte of the value arrives.
	for {
		dec.skipDelimWS()
		if dec.pos < len(dec.buf) {
			break
		}
		if dec.loaded {
			return {{IO_EOF}}
		}
		err := dec.readMore()
		if err != nil && dec.pos >= len(dec.buf) {
			if err == {{IO_EOF}} { return {{IO_EOF}} }
			return err
		}
	}

	flags := 0
	if dec.disallowUnknown { flags |= 1 }
	if dec.useNumber { flags |= 2 }

	start := dec.pos
	c0 := dec.buf[start]
	// O(N) incremental streaming delimiter scanner for compound values (`{...}` / `[...]`)
	// and strings (`"..."`): resumes from `scan` on each chunk so large JSON inputs never re-scan!
	if c0 == '{' || c0 == '[' {
		scan := start
		depth := 0
		inStr := false
		esc := false
		for {
			buf := dec.buf
			n := len(buf)
			for scan < n {
				c := buf[scan]
				if inStr {
					if esc {
						esc = false
					} else if c == '\\' {
						esc = true
					} else if c == '"' {
						inStr = false
					}
				} else if c == '"' {
					inStr = true
				} else if c == '{' || c == '[' {
					depth++
				} else if c == '}' || c == ']' {
					depth--
					if depth == 0 {
						end := scan + 1
						chunk := buf[start:end]
						dec.pos = end
						return unmarshalWithOpts(chunk, v, flags)
					}
				}
				scan++
			}
			if dec.loaded {
				return &SyntaxError{msg: "invalid JSON", Offset: int64(start + 1)}
			}
			err := dec.readMore()
			if err != nil && len(dec.buf) == n {
				if err == {{IO_EOF}} {
					return &SyntaxError{msg: "invalid JSON", Offset: int64(start + 1)}
				}
				return err
			}
		}
	}
	if c0 == '"' {
		scan := start + 1
		esc := false
		for {
			buf := dec.buf
			n := len(buf)
			for scan < n {
				c := buf[scan]
				if esc {
					esc = false
				} else if c == '\\' {
					esc = true
				} else if c == '"' {
					end := scan + 1
					chunk := buf[start:end]
					dec.pos = end
					return unmarshalWithOpts(chunk, v, flags)
				}
				scan++
			}
			if dec.loaded {
				return &SyntaxError{msg: "invalid JSON", Offset: int64(start + 1)}
			}
			err := dec.readMore()
			if err != nil && len(dec.buf) == n {
				if err == {{IO_EOF}} {
					return &SyntaxError{msg: "invalid JSON", Offset: int64(start + 1)}
				}
				return err
			}
		}
	}

	// Small primitive values (numbers, true, false, null).
	for {
		end := gantryJsonRt.ScanOne(dec.buf, dec.pos)
		if end >= 0 {
			// If a bare number runs to the exact end of the currently buffered chunk and
			// the reader has not hit EOF yet, read once more to avoid splitting digits.
			if end == len(dec.buf) && !dec.loaded && (c0 == '-' || (c0 >= '0' && c0 <= '9')) {
				_ = dec.readMore()
				continue
			}
			chunk := dec.buf[dec.pos:end]
			dec.pos = end
			return unmarshalWithOpts(chunk, v, flags)
		}
		if dec.loaded {
			if end == -2 {
				return {{IO_EOF}}
			}
			return &SyntaxError{msg: "invalid JSON", Offset: int64(dec.pos + 1)}
		}
		err := dec.readMore()
		if err != nil && dec.pos >= len(dec.buf) {
			if err == {{IO_EOF}} { return {{IO_EOF}} }
			return err
		}
	}
}
func (dec *Decoder) Token() (Token, error) {
	for {
		dec.skipDelimWS()
		if dec.pos < len(dec.buf) {
			c := dec.buf[dec.pos]
			if c == '{' || c == '}' || c == '[' || c == ']' {
				dec.pos++
				return Delim(c), nil
			}
			var val any
			if err := dec.Decode(&val); err != nil { return nil, err }
			return val, nil
		}
		if dec.loaded {
			return nil, {{IO_EOF}}
		}
		err := dec.readMore()
		if err != nil && dec.pos >= len(dec.buf) {
			if err == {{IO_EOF}} { return nil, {{IO_EOF}} }
			return nil, err
		}
	}
}
