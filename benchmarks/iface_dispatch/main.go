package main

type Stepper interface {
	Step(acc uint64, i uint64) uint64
}

type AddStep struct{ bias uint64 }

func (a AddStep) Step(acc uint64, i uint64) uint64 { return acc + (i ^ a.bias) }

type MulStep struct{ factor uint64 }

func (m MulStep) Step(acc uint64, i uint64) uint64 { return (acc*m.factor + i) ^ (acc >> 7) }

type RotStep struct{ shift uint }

func (r RotStep) Step(acc uint64, i uint64) uint64 {
	return ((acc << r.shift) | (acc >> (64 - r.shift))) ^ (i * 0x9e3779b97f4a7c15)
}

type MixStep struct{ mask uint64 }

func (x MixStep) Step(acc uint64, i uint64) uint64 { return (acc ^ (i + x.mask)) * 0x5851f42d4c957f2d }

func dispatchLoop(steps []Stepper, n uint64) uint64 {
	var acc uint64 = 0xcbf29ce484222325
	m := uint64(len(steps))
	for i := uint64(0); i < n; i++ {
		s := steps[i%m]
		acc = s.Step(acc, i)
		if (i & 1023) == 0 {
			switch v := s.(type) {
			case AddStep:
				acc ^= v.bias
			case MulStep:
				acc += v.factor
			case RotStep:
				acc ^= uint64(v.shift)
			case MixStep:
				acc += v.mask
			}
		}
	}
	return acc
}

func main() {
	steps := []Stepper{
		AddStep{bias: 0x12345},
		MulStep{factor: 6364136223846793005},
		RotStep{shift: 13},
		MixStep{mask: 0xfeedface},
	}
	println(dispatchLoop(steps, 10000000))
}
