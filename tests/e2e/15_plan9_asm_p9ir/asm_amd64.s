//go:build amd64

#include "textflag.h"

// func AddMul(a, b, c uint64) uint64
TEXT ·AddMul(SB), NOSPLIT, $0-32
	MOVQ	a+0(FP), AX
	ADDQ	b+8(FP), AX
	IMULQ	c+16(FP), AX
	MOVQ	AX, ret+24(FP)
	RET

// func XorMix(a, b uint64) uint64
TEXT ·XorMix(SB), NOSPLIT, $0-24
	MOVQ	a+0(FP), AX
	MOVQ	b+8(FP), BX
	MOVQ	AX, CX
	XORQ	BX, CX
	ANDQ	BX, AX
	ADDQ	CX, AX
	MOVQ	AX, ret+16(FP)
	RET

// func SumSlice(xs []uint64) uint64
TEXT ·SumSlice(SB), NOSPLIT, $0-32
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

// func CountByteStr(s string, target byte) int
TEXT ·CountByteStr(SB), NOSPLIT, $0-32
	MOVQ	s_base+0(FP), SI
	MOVQ	s_len+8(FP), CX
	MOVBLZX	target+16(FP), DX
	XORQ	AX, AX
loop:
	TESTQ	CX, CX
	JZ	done
	MOVBLZX	(SI), BX
	CMPQ	BX, DX
	JNE	next
	INCQ	AX
next:
	INCQ	SI
	DECQ	CX
	JMP	loop
done:
	MOVQ	AX, ret+24(FP)
	RET
