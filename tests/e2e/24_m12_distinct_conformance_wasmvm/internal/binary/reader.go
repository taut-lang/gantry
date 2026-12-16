package binary

// Minimal LEB128 + slice-cap reader sharing package short-name `binary` with stdlib `encoding/binary`
// to verify Go Spec per-file import alias isolation across files in the same package!
type Reader struct {
	buf []byte
	pos int
}

func NewReader(data []byte) *Reader {
	// 3-index slice cap clamping (`a[lo:hi:max]`)
	clamped := data[0:len(data):len(data)]
	return &Reader{buf: clamped}
}

func (r *Reader) Remaining() int {
	return len(r.buf) - r.pos
}

func (r *Reader) ReadU32LEB() uint32 {
	var out uint32
	var shift uint
	for r.pos < len(r.buf) {
		b := r.buf[r.pos]
		r.pos++
		out |= uint32(b&0x7f) << shift
		if b&0x80 == 0 {
			return out
		}
		shift += 7
	}
	return out
}
