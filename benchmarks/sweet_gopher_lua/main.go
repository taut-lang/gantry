package main

import (
	"fmt"
)

// Sweet-class `gopher-lua` register-based bytecode VM interpreter & dynamic table engine.
// Exercises dense VM opcode switch dispatch, tagged dynamic Lua values (`LValue` interface),
// hybrid array+hash Lua tables, recursive call frames, and GC object churn.

type LType int

const (
	LTNil LType = iota
	LTBool
	LTInt
	LTString
	LTTable
)

type LValue interface {
	Type() LType
	AsInt() int64
}

type lNil struct{}
type lBool bool
type lInt int64
type lString string

type lTable struct {
	arr  []LValue
	hash map[string]LValue
}

func (lNil) Type() LType    { return LTNil }
func (lNil) AsInt() int64   { return 0 }
func (b lBool) Type() LType { return LTBool }
func (b lBool) AsInt() int64 {
	if b {
		return 1
	}
	return 0
}
func (n lInt) Type() LType    { return LTInt }
func (n lInt) AsInt() int64   { return int64(n) }
func (s lString) Type() LType { return LTString }
func (s lString) AsInt() int64 {
	return int64(len(s))
}
func (t *lTable) Type() LType  { return LTTable }
func (t *lTable) AsInt() int64 { return int64(len(t.arr) + len(t.hash)) }

var nilVal LValue = lNil{}

func newTable(arrHint int) *lTable {
	return &lTable{
		arr:  make([]LValue, arrHint),
		hash: make(map[string]LValue, 8),
	}
}

func (t *lTable) get(k LValue) LValue {
	switch kv := k.(type) {
	case lInt:
		idx := int(kv)
		if idx >= 0 && idx < len(t.arr) {
			if v := t.arr[idx]; v != nil {
				return v
			}
		}
		return nilVal
	case lString:
		if v, ok := t.hash[string(kv)]; ok {
			return v
		}
		return nilVal
	default:
		return nilVal
	}
}

func (t *lTable) set(k, v LValue) {
	switch kv := k.(type) {
	case lInt:
		idx := int(kv)
		if idx >= 0 {
			if idx >= len(t.arr) {
				ncap := len(t.arr) * 2
				if ncap <= idx {
					ncap = idx + 1
				}
				grown := make([]LValue, ncap)
				copy(grown, t.arr)
				t.arr = grown
			}
			t.arr[idx] = v
		}
	case lString:
		t.hash[string(kv)] = v
	}
}

type opCode uint8

const (
	opLoadK opCode = iota
	opMove
	opAdd
	opSub
	opMul
	opMod
	opBitXor
	opLtJmp
	opLeJmp
	opEqJmp
	opJmp
	opNewTable
	opGetTable
	opSetTable
	opCall
	opReturn
)

type vmInst struct {
	op opCode
	a  int
	b  int
	c  int
}

type proto struct {
	numRegs int
	consts  []LValue
	code    []vmInst
}

type callFrame struct {
	fn   *proto
	base int
	pc   int
	retR int
}

type luaVM struct {
	protos []*proto
	stack  []LValue
	frames []callFrame
}

func newLuaVM(protos []*proto) *luaVM {
	return &luaVM{
		protos: protos,
		stack:  make([]LValue, 2048),
		frames: make([]callFrame, 0, 128),
	}
}

func (vm *luaVM) run(entryFn int, args ...LValue) LValue {
	fn := vm.protos[entryFn]
	for i := 0; i < len(args); i++ {
		vm.stack[i] = args[i]
	}
	vm.frames = append(vm.frames[:0], callFrame{fn: fn, base: 0, pc: 0, retR: 0})

	for len(vm.frames) > 0 {
		fi := len(vm.frames) - 1
		fr := &vm.frames[fi]
		code := fr.fn.code
		consts := fr.fn.consts
		base := fr.base
		st := vm.stack

		for fr.pc < len(code) {
			ins := code[fr.pc]
			fr.pc++
			switch ins.op {
			case opLoadK:
				st[base+ins.a] = consts[ins.b]
			case opMove:
				st[base+ins.a] = st[base+ins.b]
			case opAdd:
				st[base+ins.a] = lInt(st[base+ins.b].AsInt() + st[base+ins.c].AsInt())
			case opSub:
				st[base+ins.a] = lInt(st[base+ins.b].AsInt() - st[base+ins.c].AsInt())
			case opMul:
				st[base+ins.a] = lInt(st[base+ins.b].AsInt() * st[base+ins.c].AsInt())
			case opMod:
				d := st[base+ins.c].AsInt()
				if d == 0 {
					st[base+ins.a] = lInt(0)
				} else {
					st[base+ins.a] = lInt(st[base+ins.b].AsInt() % d)
				}
			case opBitXor:
				st[base+ins.a] = lInt(st[base+ins.b].AsInt() ^ st[base+ins.c].AsInt())
			case opLtJmp:
				if st[base+ins.a].AsInt() < st[base+ins.b].AsInt() {
					fr.pc += ins.c
				}
			case opLeJmp:
				if st[base+ins.a].AsInt() <= st[base+ins.b].AsInt() {
					fr.pc += ins.c
				}
			case opEqJmp:
				if st[base+ins.a].AsInt() == st[base+ins.b].AsInt() {
					fr.pc += ins.c
				}
			case opJmp:
				fr.pc += ins.c
			case opNewTable:
				st[base+ins.a] = newTable(ins.b)
			case opGetTable:
				tbl := st[base+ins.b].(*lTable)
				st[base+ins.a] = tbl.get(st[base+ins.c])
			case opSetTable:
				tbl := st[base+ins.a].(*lTable)
				tbl.set(st[base+ins.b], st[base+ins.c])
			case opCall:
				// ins.a = dest reg, ins.b = proto idx, ins.c = first arg reg (2 args copied)
				callee := vm.protos[ins.b]
				newBase := base + fr.fn.numRegs
				if newBase+callee.numRegs >= len(vm.stack) {
					grown := make([]LValue, len(vm.stack)*2)
					copy(grown, vm.stack)
					vm.stack = grown
					st = vm.stack
				}
				st[newBase+0] = st[base+ins.c]
				st[newBase+1] = st[base+ins.c+1]
				vm.frames = append(vm.frames, callFrame{
					fn:   callee,
					base: newBase,
					pc:   0,
					retR: base + ins.a,
				})
				goto nextFrame
			case opReturn:
				retVal := st[base+ins.a]
				retSlot := fr.retR
				vm.frames = vm.frames[:fi]
				if len(vm.frames) == 0 {
					return retVal
				}
				vm.stack[retSlot] = retVal
				goto nextFrame
			}
		}
		vm.frames = vm.frames[:fi]
	nextFrame:
	}
	return nilVal
}

// Proto 0: `sieveAndHash(limit, iters)` — fills Lua table array [0..limit], runs Sieve of Eratosthenes,
// updates hash metadata keys, calls Proto 1 (`mixStep`) per prime, returns checksum.
func buildSieveProto() *proto {
	// Carefully indexed bytecode for:
	//   acc = 0
	//   for iter = 0; iter < iters; iter++:
	//     tbl = newTable(64)
	//     for i = 2; i < limit; i++: tbl[i] = 1
	//     for i = 2; i*i < limit; i++:
	//       if tbl[i] != 0:
	//         for j = i*i; j < limit; j += i: tbl[j] = 0
	//     count = 0
	//     for i = 2; i < limit; i++:
	//       if tbl[i] != 0:
	//         count++
	//         acc = mixStep(acc, i)
	//     tbl["count"] = count
	//     tbl["sum"] = acc
	//     acc = acc ^ tbl["count"]
	//   return acc
	return &proto{
		numRegs: 17,
		consts: []LValue{
			lInt(0),
			lInt(1),
			lInt(2),
			lString("count"),
			lString("sum"),
		},
		code: []vmInst{
			/* 00 */ {opLoadK, 7, 0, 0},    // r7 = 0
			/* 01 */ {opLoadK, 5, 1, 0},    // r5 = 1
			/* 02 */ {opLoadK, 6, 2, 0},    // r6 = 2
			/* 03 */ {opLoadK, 14, 3, 0},   // r14 = "count"
			/* 04 */ {opLoadK, 15, 4, 0},   // r15 = "sum"
			/* 05 */ {opLoadK, 9, 0, 0},    // r9 (acc) = 0
			/* 06 */ {opLoadK, 10, 0, 0},   // r10 (iter) = 0
			// outer loop header (pc=7)
			/* 07 */ {opLeJmp, 1, 10, 35},  // if iters <= iter -> pc = 8 + 35 = 43 (return)
			/* 08 */ {opNewTable, 2, 64, 0},
			/* 09 */ {opMove, 3, 6, 0},     // i = 2
			// init loop (pc=10)
			/* 10 */ {opLeJmp, 0, 3, 3},    // if limit <= i -> pc = 11 + 3 = 14
			/* 11 */ {opSetTable, 2, 3, 5}, // tbl[i] = 1
			/* 12 */ {opAdd, 3, 3, 5},      // i++
			/* 13 */ {opJmp, 0, 0, -4},     // pc = 14 - 4 = 10
			// sieve outer (pc=14)
			/* 14 */ {opMove, 3, 6, 0},     // i = 2
			/* 15 */ {opMul, 13, 3, 3},     // r13 = i * i
			/* 16 */ {opLeJmp, 0, 13, 9},   // if limit <= i*i -> pc = 17 + 9 = 26
			/* 17 */ {opGetTable, 8, 2, 3}, // r8 = tbl[i]
			/* 18 */ {opEqJmp, 8, 7, 5},    // if r8 == 0 -> pc = 19 + 5 = 24
			/* 19 */ {opMove, 4, 13, 0},    // j = i * i
			// mark loop (pc=20)
			/* 20 */ {opLeJmp, 0, 4, 3},    // if limit <= j -> pc = 21 + 3 = 24
			/* 21 */ {opSetTable, 2, 4, 7}, // tbl[j] = 0
			/* 22 */ {opAdd, 4, 4, 3},      // j += i
			/* 23 */ {opJmp, 0, 0, -4},     // pc = 24 - 4 = 20
			/* 24 */ {opAdd, 3, 3, 5},      // i++
			/* 25 */ {opJmp, 0, 0, -11},    // pc = 26 - 11 = 15
			// collect primes (pc=26)
			/* 26 */ {opLoadK, 16, 0, 0},   // count = 0
			/* 27 */ {opMove, 3, 6, 0},     // i = 2
			/* 28 */ {opLeJmp, 0, 3, 8},    // if limit <= i -> pc = 29 + 8 = 37
			/* 29 */ {opGetTable, 8, 2, 3}, // r8 = tbl[i]
			/* 30 */ {opEqJmp, 8, 7, 4},    // if r8 == 0 -> pc = 31 + 4 = 35
			/* 31 */ {opAdd, 16, 16, 5},    // count++
			/* 32 */ {opMove, 11, 9, 0},    // arg0 = acc
			/* 33 */ {opMove, 12, 3, 0},    // arg1 = i
			/* 34 */ {opCall, 9, 1, 11},    // acc = mixStep(acc, i)
			/* 35 */ {opAdd, 3, 3, 5},      // i++
			/* 36 */ {opJmp, 0, 0, -9},     // pc = 37 - 9 = 28
			// hash ops + outer latch (pc=37)
			/* 37 */ {opSetTable, 2, 14, 16}, // tbl["count"] = count
			/* 38 */ {opSetTable, 2, 15, 9},  // tbl["sum"] = acc
			/* 39 */ {opGetTable, 8, 2, 14},  // r8 = tbl["count"]
			/* 40 */ {opBitXor, 9, 9, 8},     // acc ^= count
			/* 41 */ {opAdd, 10, 10, 5},      // iter++
			/* 42 */ {opJmp, 0, 0, -36},      // pc = 43 - 36 = 7
			/* 43 */ {opReturn, 9, 0, 0},
		},
	}
}

// Proto 1: `mixStep(acc, p)` -> ((acc * 31 + p) ^ (p * 17)) % 1000000007
func buildMixProto() *proto {
	return &proto{
		numRegs: 8,
		consts: []LValue{
			lInt(31),
			lInt(17),
			lInt(1000000007),
		},
		code: []vmInst{
			{opLoadK, 2, 0, 0},    // r2 = 31
			{opLoadK, 3, 1, 0},    // r3 = 17
			{opLoadK, 4, 2, 0},    // r4 = 1000000007
			{opMul, 5, 0, 2},      // r5 = acc * 31
			{opAdd, 5, 5, 1},      // r5 = acc * 31 + p
			{opMul, 6, 1, 3},      // r6 = p * 17
			{opBitXor, 5, 5, 6},   // r5 ^= p * 17
			{opMod, 5, 5, 4},      // r5 %= 1000000007
			{opReturn, 5, 0, 0},
		},
	}
}

func main() {
	vm := newLuaVM([]*proto{
		buildSieveProto(),
		buildMixProto(),
	})
	res := vm.run(0, lInt(1200), lInt(90))
	fmt.Println(res.AsInt())
}
