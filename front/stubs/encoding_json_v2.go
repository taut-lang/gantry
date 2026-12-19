package json

import (
	"bytes"
	jsonv1 "encoding/json"
	{{INTERNAL_IMPORT}}"encoding/json/jsontext"
	"errors"
	"io"
)

type Options = jsontext.Options

var (
	ErrUnknownName = errors.New("unknown object member name")
	SkipFunc       = errors.New("skip function")
)

type SemanticError struct {
	ByteOffset  int64
	JSONPointer jsontext.Pointer
	JSONKind    jsontext.Kind
	JSONValue   jsontext.Value
	Err         error
	action      string
	member      string
}

func (e *SemanticError) Error() string {
	if e == nil {
		return "<nil>"
	}
	msg := "json"
	if e.action != "" {
		msg += ": cannot " + e.action
	}
	if e.member != "" {
		msg += " member " + e.member
	}
	if e.Err != nil {
		msg += ": " + e.Err.Error()
	}
	return msg
}

func (e *SemanticError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Err
}

type Marshaler interface {
	MarshalJSON() ([]byte, error)
}

type Unmarshaler interface {
	UnmarshalJSON([]byte) error
}

type MarshalerTo interface {
	MarshalJSONTo(*jsontext.Encoder) error
}

type UnmarshalerFrom interface {
	UnmarshalJSONFrom(*jsontext.Decoder) error
}

type marshalerEntry struct {
	fn func(*jsontext.Encoder, any) (bool, error)
}

type unmarshalerEntry struct {
	fn func(*jsontext.Decoder, []byte, any) (bool, error)
}

type Marshalers struct {
	entries []marshalerEntry
}

type Unmarshalers struct {
	entries []unmarshalerEntry
}

func MarshalFunc[T any](fn func(T) ([]byte, error)) *Marshalers {
	return &Marshalers{
		entries: []marshalerEntry{
			{
				fn: func(enc *jsontext.Encoder, in any) (bool, error) {
					v, ok := in.(T)
					if !ok {
						return false, nil
					}
					b, err := fn(v)
					if err != nil {
						if err == SkipFunc {
							return false, nil
						}
						return true, err
					}
					return true, enc.WriteValue(b)
				},
			},
		},
	}
}

func MarshalToFunc[T any](fn func(*jsontext.Encoder, T) error) *Marshalers {
	return &Marshalers{
		entries: []marshalerEntry{
			{
				fn: func(enc *jsontext.Encoder, in any) (bool, error) {
					v, ok := in.(T)
					if !ok {
						return false, nil
					}
					err := fn(enc, v)
					if err == SkipFunc {
						return false, nil
					}
					return true, err
				},
			},
		},
	}
}

func UnmarshalFunc[T any](fn func([]byte, T) error) *Unmarshalers {
	return &Unmarshalers{
		entries: []unmarshalerEntry{
			{
				fn: func(dec *jsontext.Decoder, raw []byte, out any) (bool, error) {
					v, ok := out.(T)
					if !ok {
						return false, nil
					}
					err := fn(raw, v)
					if err == SkipFunc {
						return false, nil
					}
					return true, err
				},
			},
		},
	}
}

func UnmarshalFromFunc[T any](fn func(*jsontext.Decoder, T) error) *Unmarshalers {
	return &Unmarshalers{
		entries: []unmarshalerEntry{
			{
				fn: func(dec *jsontext.Decoder, raw []byte, out any) (bool, error) {
					v, ok := out.(T)
					if !ok {
						return false, nil
					}
					sub := jsontext.NewDecoder(bytes.NewReader(raw))
					err := fn(sub, v)
					if err == SkipFunc {
						return false, nil
					}
					return true, err
				},
			},
		},
	}
}

func JoinMarshalers(ms ...*Marshalers) *Marshalers {
	out := &Marshalers{}
	for _, m := range ms {
		if m != nil {
			out.entries = append(out.entries, m.entries...)
		}
	}
	return out
}

func JoinUnmarshalers(us ...*Unmarshalers) *Unmarshalers {
	out := &Unmarshalers{}
	for _, u := range us {
		if u != nil {
			out.entries = append(out.entries, u.entries...)
		}
	}
	return out
}

const (
	optDeterministic            = 1
	optRejectUnknownMembers     = 2
	optDiscardUnknownMembers    = 3
	optOmitZeroStructFields     = 4
	optStringifyNumbers         = 5
	optMatchCaseInsensitive     = 6
	optFormatNilMapAsNull       = 7
	optFormatNilSliceAsNull     = 8
)

type boolOpt struct {
	kind int
	val  bool
}

type marshalersOpt struct {
	m *Marshalers
}

type unmarshalersOpt struct {
	u *Unmarshalers
}

type joinedOpts []Options

{{OPT_METHODS}}

func Deterministic(v bool) Options             { return boolOpt{kind: optDeterministic, val: v} }
func RejectUnknownMembers(v bool) Options      { return boolOpt{kind: optRejectUnknownMembers, val: v} }
func DiscardUnknownMembers(v bool) Options     { return boolOpt{kind: optDiscardUnknownMembers, val: v} }
func OmitZeroStructFields(v bool) Options      { return boolOpt{kind: optOmitZeroStructFields, val: v} }
func StringifyNumbers(v bool) Options          { return boolOpt{kind: optStringifyNumbers, val: v} }
func MatchCaseInsensitiveNames(v bool) Options { return boolOpt{kind: optMatchCaseInsensitive, val: v} }
func FormatNilMapAsNull(v bool) Options        { return boolOpt{kind: optFormatNilMapAsNull, val: v} }
func FormatNilSliceAsNull(v bool) Options      { return boolOpt{kind: optFormatNilSliceAsNull, val: v} }
func WithMarshalers(v *Marshalers) Options     { return &marshalersOpt{m: v} }
func WithUnmarshalers(v *Unmarshalers) Options { return &unmarshalersOpt{u: v} }
func JoinOptions(opts ...Options) Options      { return joinedOpts(opts) }

func lookupBoolOpt(opts Options, kind int) (bool, bool) {
	if opts == nil {
		return false, false
	}
	if b, ok := opts.(boolOpt); ok {
		if b.kind == kind {
			return b.val, true
		}
		return false, false
	}
	if js, ok := opts.(joinedOpts); ok {
		found := false
		val := false
		for _, o := range js {
			if v, ok2 := lookupBoolOpt(o, kind); ok2 {
				val = v
				found = true
			}
		}
		return val, found
	}
	return false, false
}

func lookupMarshalersOpt(opts Options) (*Marshalers, bool) {
	if opts == nil {
		return nil, false
	}
	if mo, ok := opts.(*marshalersOpt); ok {
		return mo.m, true
	}
	if js, ok := opts.(joinedOpts); ok {
		var res *Marshalers
		found := false
		for _, o := range js {
			if m, ok2 := lookupMarshalersOpt(o); ok2 {
				res = m
				found = true
			}
		}
		return res, found
	}
	return nil, false
}

func lookupUnmarshalersOpt(opts Options) (*Unmarshalers, bool) {
	if opts == nil {
		return nil, false
	}
	if uo, ok := opts.(*unmarshalersOpt); ok {
		return uo.u, true
	}
	if js, ok := opts.(joinedOpts); ok {
		var res *Unmarshalers
		found := false
		for _, o := range js {
			if u, ok2 := lookupUnmarshalersOpt(o); ok2 {
				res = u
				found = true
			}
		}
		return res, found
	}
	return nil, false
}

func GetOption[T any](opts Options, setter func(T) Options) (T, bool) {
	var zero T
	if opts == nil || setter == nil {
		return zero, false
	}
	probe := setter(zero)
	if pb, ok := probe.(boolOpt); ok {
		if v, found := lookupBoolOpt(opts, pb.kind); found {
			if tv, ok2 := any(v).(T); ok2 {
				return tv, true
			}
		}
		return zero, false
	}
	if _, ok := probe.(*marshalersOpt); ok {
		if m, found := lookupMarshalersOpt(opts); found {
			if tv, ok2 := any(m).(T); ok2 {
				return tv, true
			}
		}
		return zero, false
	}
	if _, ok := probe.(*unmarshalersOpt); ok {
		if u, found := lookupUnmarshalersOpt(opts); found {
			if tv, ok2 := any(u).(T); ok2 {
				return tv, true
			}
		}
		return zero, false
	}
	return zero, false
}

func collectMarshalers(opts []Options) *Marshalers {
	var out *Marshalers
	for _, o := range opts {
		if m, ok := lookupMarshalersOpt(o); ok && m != nil {
			out = JoinMarshalers(out, m)
		}
	}
	return out
}

func collectUnmarshalers(opts []Options) *Unmarshalers {
	var out *Unmarshalers
	for _, o := range opts {
		if u, ok := lookupUnmarshalersOpt(o); ok && u != nil {
			out = JoinUnmarshalers(out, u)
		}
	}
	return out
}

func isRejectUnknown(opts []Options) bool {
	reject := false
	for _, o := range opts {
		if v, ok := lookupBoolOpt(o, optRejectUnknownMembers); ok {
			reject = v
		}
	}
	return reject
}

func MarshalEncode(enc *jsontext.Encoder, in any, opts ...Options) error {
	if enc == nil {
		return errors.New("json: nil Encoder")
	}
	if ms := collectMarshalers(opts); ms != nil {
		for _, e := range ms.entries {
			matched, err := e.fn(enc, in)
			if matched {
				return err
			}
		}
	}
	if mt, ok := in.(MarshalerTo); ok {
		return mt.MarshalJSONTo(enc)
	}
	if m, ok := in.(Marshaler); ok {
		b, err := m.MarshalJSON()
		if err != nil {
			return err
		}
		return enc.WriteValue(b)
	}
	b, err := jsonv1.Marshal(in)
	if err != nil {
		return err
	}
	return enc.WriteValue(b)
}

func MarshalWrite(w io.Writer, in any, opts ...Options) error {
	enc := jsontext.NewEncoder(w)
	return MarshalEncode(enc, in, opts...)
}

func Marshal(in any, opts ...Options) ([]byte, error) {
	var buf bytes.Buffer
	if err := MarshalWrite(&buf, in, opts...); err != nil {
		return nil, err
	}
	b := buf.Bytes()
	for len(b) > 0 && (b[len(b)-1] == '\n' || b[len(b)-1] == '\r') {
		b = b[:len(b)-1]
	}
	return b, nil
}

func extractTopObjectKeys(raw []byte) ([]string, bool) {
	dec := jsontext.NewDecoder(bytes.NewReader(raw))
	tok, err := dec.ReadToken()
	if err != nil || tok.Kind() != '{' {
		return nil, false
	}
	var keys []string
	for dec.PeekKind() != '}' {
		kt, err := dec.ReadToken()
		if err != nil {
			return nil, false
		}
		keys = append(keys, kt.String())
		if err := dec.SkipValue(); err != nil {
			return nil, false
		}
	}
	return keys, true
}

func UnmarshalDecode(dec *jsontext.Decoder, out any, opts ...Options) error {
	if dec == nil {
		return errors.New("json: nil Decoder")
	}
	raw, err := dec.ReadValue()
	if err != nil {
		return err
	}
	if !raw.IsValid() {
		return &SemanticError{action: "unmarshal", Err: errors.New("invalid JSON syntax")}
	}
	if us := collectUnmarshalers(opts); us != nil {
		for _, e := range us.entries {
			matched, err := e.fn(dec, raw, out)
			if matched {
				return err
			}
		}
	}
	if uf, ok := out.(UnmarshalerFrom); ok {
		sub := jsontext.NewDecoder(bytes.NewReader(raw))
		return uf.UnmarshalJSONFrom(sub)
	}
	if u, ok := out.(Unmarshaler); ok {
		return u.UnmarshalJSON(raw)
	}
	if err := jsonv1.Unmarshal(raw, out); err != nil {
		return err
	}
	if isRejectUnknown(opts) {
		if inKeys, ok := extractTopObjectKeys(raw); ok {
			if roundtrip, merr := jsonv1.Marshal(out); merr == nil {
				if knownKeys, ok2 := extractTopObjectKeys(roundtrip); ok2 {
					known := make(map[string]bool, len(knownKeys))
					for _, k := range knownKeys {
						known[k] = true
					}
					for _, k := range inKeys {
						if !known[k] {
							return &SemanticError{
								action: "unmarshal",
								member: k,
								Err:    ErrUnknownName,
							}
						}
					}
				}
			}
		}
	}
	return nil
}

func UnmarshalRead(r io.Reader, out any, opts ...Options) error {
	dec := jsontext.NewDecoder(r)
	return UnmarshalDecode(dec, out, opts...)
}

func Unmarshal(in []byte, out any, opts ...Options) error {
	return UnmarshalRead(bytes.NewReader(in), out, opts...)
}
