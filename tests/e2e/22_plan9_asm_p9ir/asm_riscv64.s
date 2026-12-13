//go:build riscv64

#include "textflag.h"

// func add64(a, b uint64) uint64
TEXT ·add64(SB), NOSPLIT, $0-24
	MOV	a+0(FP), X10
	MOV	b+8(FP), X11
	ADD	X11, X10, X10
	MOV	X10, ret+16(FP)
	RET

// func sumSlice(xs []uint64) uint64
TEXT ·sumSlice(SB), NOSPLIT, $0-32
	MOV	xs_base+0(FP), X10
	MOV	xs_len+8(FP), X11
	MOV	ZERO, X12
loop:
	BEQZ	X11, done
	MOV	(X10), X13
	ADD	X13, X12, X12
	ADD	$8, X10, X10
	ADD	$-1, X11, X11
	JMP	loop
done:
	MOV	X12, ret+24(FP)
	RET

// func xorBlocks(dst, a, b []byte) int
TEXT ·xorBlocks(SB), NOSPLIT, $0-80
	MOV	dst_base+0(FP), X10
	MOV	dst_len+8(FP), X11
	MOV	a_base+24(FP), X12
	MOV	a_len+32(FP), X13
	MOV	b_base+48(FP), X14
	MOV	b_len+56(FP), X15
	BGE	X13, X11, chk_b
	MOV	X13, X11
chk_b:
	BGE	X15, X11, start
	MOV	X15, X11
start:
	MOV	X11, X16
loop:
	BEQZ	X11, done
	MOVBU	(X12), X17
	MOVBU	(X14), X18
	XOR	X18, X17, X17
	MOVB	X17, (X10)
	ADD	$1, X10, X10
	ADD	$1, X12, X12
	ADD	$1, X14, X14
	ADD	$-1, X11, X11
	JMP	loop
done:
	MOV	X16, ret+72(FP)
	RET

// func rotlMix64(x, k uint64) uint64
TEXT ·rotlMix64(SB), NOSPLIT, $0-24
	MOV	x+0(FP), X10
	MOV	k+8(FP), X11
	SLL	$13, X10, X12
	SRL	$51, X10, X13
	OR	X13, X12, X12
	XOR	X11, X12, X12
	AND	X11, X10, X14
	ADD	X14, X12, X10
	MOV	X10, ret+16(FP)
	RET
