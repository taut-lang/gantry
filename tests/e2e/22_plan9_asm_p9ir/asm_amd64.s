//go:build amd64

#include "textflag.h"

// func add64(a, b uint64) uint64
TEXT ·add64(SB), NOSPLIT, $0-24
	MOVQ	a+0(FP), AX
	ADDQ	b+8(FP), AX
	MOVQ	AX, ret+16(FP)
	RET

// func sumSlice(xs []uint64) uint64
TEXT ·sumSlice(SB), NOSPLIT, $0-32
	MOVQ	xs_base+0(FP), SI
	MOVQ	xs_len+8(FP), CX
	XORQ	AX, AX
loop:
	TESTQ	CX, CX
	JZ	done
	ADDQ	(SI), AX
	ADDQ	$8, SI
	DECQ	CX
	JMP	loop
done:
	MOVQ	AX, ret+24(FP)
	RET

// func xorBlocks(dst, a, b []byte) int
TEXT ·xorBlocks(SB), NOSPLIT, $0-80
	MOVQ	dst_base+0(FP), DI
	MOVQ	dst_len+8(FP), CX
	MOVQ	a_base+24(FP), SI
	MOVQ	a_len+32(FP), DX
	MOVQ	b_base+48(FP), R8
	MOVQ	b_len+56(FP), R9
	CMPQ	CX, DX
	JLE	chk_b
	MOVQ	DX, CX
chk_b:
	CMPQ	CX, R9
	JLE	start
	MOVQ	R9, CX
start:
	MOVQ	CX, AX
loop:
	TESTQ	CX, CX
	JZ	done
	MOVBLZX	(SI), BX
	MOVBLZX	(R8), R10
	XORQ	R10, BX
	MOVB	BL, (DI)
	INCQ	DI
	INCQ	SI
	INCQ	R8
	DECQ	CX
	JMP	loop
done:
	MOVQ	AX, ret+72(FP)
	RET

// func rotlMix64(x, k uint64) uint64
TEXT ·rotlMix64(SB), NOSPLIT, $0-24
	MOVQ	x+0(FP), AX
	MOVQ	k+8(FP), BX
	MOVQ	AX, CX
	ROLQ	$13, CX
	XORQ	BX, CX
	ANDQ	BX, AX
	ADDQ	CX, AX
	MOVQ	AX, ret+16(FP)
	RET
