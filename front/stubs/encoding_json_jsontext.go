package jsontext

{{IO_DECLS}}type Options any
type Pointer string
type Kind byte
type Value []byte
func (v Value) IsValid() bool { return len(v) > 0 }
type Encoder struct { w {{IO_WRITER}} }
type Decoder struct { r {{IO_READER}} }

func NewEncoder(w {{IO_WRITER}}) *Encoder { return &Encoder{w: w} }
func NewDecoder(r {{IO_READER}}) *Decoder { return &Decoder{r: r} }

func (e *Encoder) WriteValue(v []byte) error {
	if e == nil || e.w == nil { return nil }
	_, err := e.w.Write(v)
	return err
}

func (d *Decoder) ReadValue() ([]byte, error) {
	if d == nil || d.r == nil { return nil, nil }
	var all []byte
	var tmp [256]byte
	for {
		n, err := d.r.Read(tmp[:])
		if n > 0 { all = append(all, tmp[:n]...) }
		if err != nil { break }
	}
	s, e := 0, len(all)
	for s < e && (all[s] == ' ' || all[s] == '\t' || all[s] == '\n' || all[s] == '\r') { s++ }
	for e > s && (all[e-1] == ' ' || all[e-1] == '\t' || all[e-1] == '\n' || all[e-1] == '\r') { e-- }
	return all[s:e], nil
}
