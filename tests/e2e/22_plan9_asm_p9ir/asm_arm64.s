//go:build arm64

#include "textflag.h"

// func add64(a, b uint64) uint64
TEXT ·add64(SB), NOSPLIT, $0-24
	MOVD	a+0(FP), R0
	MOVD	b+8(FP), R1
	ADD	R1, R0, R0
	MOVD	R0, ret+16(FP)
	RET

// func sumSlice(xs []uint64) uint64
TEXT ·sumSlice(SB), NOSPLIT, $0-32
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

// func xorBlocks(dst, a, b []byte) int
TEXT ·xorBlocks(SB), NOSPLIT, $0-80
	MOVD	dst_base+0(FP), R0
	MOVD	dst_len+8(FP), R1
	MOVD	a_base+24(FP), R2
	MOVD	a_len+32(FP), R3
	MOVD	b_base+48(FP), R4
	MOVD	b_len+56(FP), R5
	// n = min(dst_len, a_len, b_len)
	CMP	R3, R1
	BLE	chk_b
	MOVD	R3, R1
chk_b:
	CMP	R5, R1
	BLE	start
	MOVD	R5, R1
start:
	MOVD	R1, R6
loop:
	CBZ	R1, done
	MOVBU	(R2), R7
	MOVBU	(R4), R8
	EOR	R8, R7, R7
	MOVB	R7, (R0)
	ADD	$1, R0, R0
	ADD	$1, R2, R2
	ADD	$1, R4, R4
	SUB	$1, R1, R1
	B	loop
done:
	MOVD	R6, ret+72(FP)
	RET

// func rotlMix64(x, k uint64) uint64
// rotl64(x, 13) == ror64(x, 51)
TEXT ·rotlMix64(SB), NOSPLIT, $0-24
	MOVD	x+0(FP), R0
	MOVD	k+8(FP), R1
	ROR	$51, R0, R2
	EOR	R1, R2, R2
	AND	R1, R0, R3
	ADD	R3, R2, R0
	MOVD	R0, ret+16(FP)
	RET
