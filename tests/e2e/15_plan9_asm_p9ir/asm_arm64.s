//go:build arm64

#include "textflag.h"

// func AddMul(a, b, c uint64) uint64
TEXT ·AddMul(SB), NOSPLIT, $0-32
	MOVD	a+0(FP), R0
	MOVD	b+8(FP), R1
	MOVD	c+16(FP), R2
	ADD	R1, R0, R0
	MUL	R2, R0, R0
	MOVD	R0, ret+24(FP)
	RET

// func XorMix(a, b uint64) uint64
TEXT ·XorMix(SB), NOSPLIT, $0-24
	MOVD	a+0(FP), R0
	MOVD	b+8(FP), R1
	EOR	R1, R0, R2
	AND	R1, R0, R3
	ADD	R3, R2, R0
	MOVD	R0, ret+16(FP)
	RET

// func SumSlice(xs []uint64) uint64
TEXT ·SumSlice(SB), NOSPLIT, $0-32
	MOVD	xs_base+0(FP), R0
	MOVD	xs_len+8(FP), R1
	MOVD	$0, R2
loop:
	CBZ	R1, done
	MOVD	(R0), R3
	ADD	R3, R2, R2
	ADD	$8, R0, R0
	SUB	$1, R1, R1
	B	loop
done:
	MOVD	R2, ret+24(FP)
	RET

// func CountByteStr(s string, target byte) int
TEXT ·CountByteStr(SB), NOSPLIT, $0-32
	MOVD	s_base+0(FP), R0
	MOVD	s_len+8(FP), R1
	MOVBU	target+16(FP), R2
	MOVD	$0, R3
loop:
	CBZ	R1, done
	MOVBU	(R0), R4
	CMP	R2, R4
	BNE	next
	ADD	$1, R3, R3
next:
	ADD	$1, R0, R0
	SUB	$1, R1, R1
	B	loop
done:
	MOVD	R3, ret+24(FP)
	RET
