package main

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"math"
	"math/bits"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
)

// File A imports stdlib `encoding/binary` while File B (`wasm_helper.go`) imports
// `m12e2e/internal/binary` — both named `binary` in different files of `package main`!
func readBE32(b []byte) uint32 {
	return binary.BigEndian.Uint32(b)
}

// 3-level promoted-method shadowing test (Go Spec §Selectors: depth 1 shadows depth 2)
type deepBackend struct{ calls int }

func (d *deepBackend) Run() int {
	d.calls += 100
	return d.calls
}

type midBackend struct {
	deepBackend
	batches int
}

func (m *midBackend) Run() int {
	m.batches++
	return m.batches
}

type outerBackend struct {
	midBackend
	interrupts int
}

func (o *outerBackend) Interrupt() { o.interrupts++ }

type runnerIface interface {
	Run() int
}

func testThreeIndexSlice() {
	base := []int{10, 20, 30, 40, 50}
	sub := base[1:3:3]
	if len(sub) != 2 || cap(sub) != 2 || sub[0] != 20 || sub[1] != 30 {
		panic("3-index slice mismatch")
	}
	grown := append(sub, 99)
	if base[3] != 40 || grown[2] != 99 {
		panic("3-index slice aliased parent backing array")
	}
}

func testSingleEvalIndexAssign() {
	arr := [3]int{1, 2, 3}
	calls := 0
	getArr := func() *[3]int {
		calls++
		return &arr
	}
	getArr()[1] = 77
	if calls != 1 || arr[1] != 77 {
		panic(fmt.Sprintf("index lhs evaluated %d times, val=%d", calls, arr[1]))
	}
}

func testRangeGcRooting() {
	var seen []string
	for _, item := range []string{"interpreter", "native", "verified"} {
		seen = append(seen, item)
		for k := 0; k < 150; k++ {
			b := make([]byte, 32)
			b[0] = byte(k)
			_ = b
		}
		runtime.GC()
		for k := 0; k < 150; k++ {
			b := make([]byte, 32)
			_ = b
		}
	}
	if strings.Join(seen, ",") != "interpreter,native,verified" {
		panic("range iterable swept by GC: " + strings.Join(seen, ","))
	}
}

func testUnsignedConstFoldAndDivMagic() {
	d := uint32(3)
	s := uint32(bits.Len32(d) - 1)
	twoPow := uint64(1) << (32 + s)
	m := (twoPow + uint64(d) - 1) / uint64(d)
	xa := ((uint64(1)<<32)/uint64(d))*uint64(d) - 1
	if (xa*m)>>(32+s) != xa/uint64(d) {
		panic("uint64(1)<<32 typed constant lost unsignedness")
	}
}

func testReflectAndJsonAndLargeFile() {
	// 1. reflect.Value.Bytes on [32]byte via fmt.Sprintf("%x", sha256.Sum256(...))
	sum := sha256.Sum256([]byte("gantry-m12"))
	gotHex := fmt.Sprintf("%x", sum)
	wantHex := fmt.Sprintf("%x", sum[:])
	if gotHex != wantHex || len(gotHex) != 64 {
		panic("array %x mismatch: " + gotHex)
	}

	// 2. reflect.Value.{SetZero, UnsafeAddr, Clear, SetMapIndex}
	v := 42
	rv := reflect.ValueOf(&v).Elem()
	if rv.UnsafeAddr() == 0 {
		panic("UnsafeAddr returned 0")
	}
	rv.SetZero()
	if v != 0 {
		panic("SetZero failed")
	}
	mp := map[string]int{"a": 1, "b": 2}
	rm := reflect.ValueOf(mp)
	rm.SetMapIndex(reflect.ValueOf("c"), reflect.ValueOf(3))
	if mp["c"] != 3 {
		panic("SetMapIndex insert failed")
	}
	rm.Clear()
	if len(mp) != 0 {
		panic("Clear failed")
	}

	// 3. RFC 8259 JSON UTF-16 surrogate pair decoding & error.Error() dispatch
	var obj struct {
		Emoji string `json:"emoji"`
	}
	if err := json.Unmarshal([]byte(`{"emoji":"\uD83D\uDE00"}`), &obj); err != nil {
		panic("surrogate json failed: " + err.Error())
	}
	if obj.Emoji != "\U0001F600" {
		panic("surrogate pair decode mismatch")
	}
	if err := json.Unmarshal([]byte(`{invalid`), &obj); err == nil || len(err.Error()) == 0 {
		panic("expected valid error.Error() on bad json")
	}

	// 4. Growable os.ReadFile (> 64 KiB) + os.Stat + filepath.Base + (*os.File).ReadAt
	dir, err := os.MkdirTemp("", "gantry_m12_")
	if err != nil {
		panic(err.Error())
	}
	defer os.RemoveAll(dir)
	bigPath := filepath.Join(dir, "big_100k.bin")
	defer os.Remove(bigPath)
	big := make([]byte, 100*1024)
	for i := range big {
		big[i] = byte((i * 31) & 0xff)
	}
	if err := os.WriteFile(bigPath, big, 0o644); err != nil {
		panic(err.Error())
	}
	fi, err := os.Stat(bigPath)
	if err != nil || fi.IsDir() || fi.Size() != int64(len(big)) || fi.Name() != "big_100k.bin" {
		panic("os.Stat mismatch")
	}
	if filepath.Base(bigPath) != "big_100k.bin" {
		panic("filepath.Base mismatch")
	}
	readBack, err := os.ReadFile(bigPath)
	if err != nil || len(readBack) != len(big) || readBack[99999] != big[99999] {
		panic(fmt.Sprintf("os.ReadFile >64KiB failed: len=%d", len(readBack)))
	}
	f, err := os.Open(bigPath)
	if err != nil {
		panic(err.Error())
	}
	var chunk [4]byte
	if n, err := f.ReadAt(chunk[:], 70000); err != nil || n != 4 || chunk[0] != big[70000] {
		panic("File.ReadAt mismatch")
	}
	_ = f.Close()
	if _, err := os.Stat(filepath.Join(dir, "missing.bin")); err == nil || !os.IsNotExist(err) || len(err.Error()) == 0 {
		panic("missing os.Stat error mismatch")
	}
}

func testComplexSmithDiv() {
	q := complex(1, 2) / complex(math.Inf(1), math.NaN())
	if real(q) != 0 || imag(q) != 0 {
		panic("complex Inf/NaN division failed")
	}
	q2 := complex(1, 0) / complex(math.MaxFloat64, math.MaxFloat64)
	if math.IsNaN(real(q2)) || math.IsNaN(imag(q2)) {
		panic("complex max-float division overflowed")
	}
}

func main() {
	testThreeIndexSlice()
	testSingleEvalIndexAssign()
	testRangeGcRooting()
	testUnsignedConstFoldAndDivMagic()
	testReflectAndJsonAndLargeFile()
	testComplexSmithDiv()

	// Promoted-method depth-1 priority over depth-2
	ob := &outerBackend{}
	var ri runnerIface = ob
	if got := ri.Run(); got != 1 || ob.batches != 1 || ob.calls != 0 {
		panic(fmt.Sprintf("promoted method depth bug: got=%d batches=%d calls=%d", got, ob.batches, ob.calls))
	}

	// Per-file import alias isolation + mini Wasm LEB128 bytecode decode/exec
	if readBE32([]byte{0x00, 0x61, 0x73, 0x6d}) != 0x0061736d {
		panic("encoding/binary BigEndian failed")
	}
	// 0x94, 0x01 = LEB128(148); 0x16 = LEB128(22); 148 + 22 = 170
	wasmSum := decodeAndEvalMiniWasm([]byte{0x41, 0x94, 0x01, 0x41, 0x16, 0x6a})
	if wasmSum != 170 {
		panic(fmt.Sprintf("mini wasm eval = %d, want 170", wasmSum))
	}
	fmt.Println("M12_E2E_OK", wasmSum)
}
