package codec

import (
	"inc_multipkg/pkg/mathx"
	"inc_multipkg/pkg/strx"
)

type Frame struct {
	ID      uint64
	Payload string
}

func EncodeChecksum(frames []Frame) uint64 {
	var acc uint64
	for i := 0; i < len(frames); i++ {
		f := frames[i]
		acc ^= mathx.Mix64(f.ID) + strx.HashBytes([]byte(f.Payload))
	}
	return acc
}
