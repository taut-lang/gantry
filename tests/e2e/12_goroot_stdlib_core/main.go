package main

import (
	"bytes"
	"cmp"
	"errors"
	"fmt"
	"go/version"
	"io"
	"maps"
	"math/bits"
	"slices"
	"sort"
	"strconv"
	"strings"
	"unicode/utf16"
	"unicode/utf8"
)

func check(cond bool, msg string) {
	if !cond {
		panic("12_goroot_stdlib_core FAILED: " + msg)
	}
}

func main() {
	// 1. cmp
	check(cmp.Compare(10, 20) == -1, "cmp.Compare int")
	check(cmp.Compare("beta", "alpha") == 1, "cmp.Compare string")
	check(cmp.Or(0, 0, 42, 99) == 42, "cmp.Or")
	check(cmp.Less(3, 5) && !cmp.Less(5, 3), "cmp.Less")

	// 2. math/bits
	check(bits.OnesCount64(0x0F0F0F0F) == 16, "bits.OnesCount64")
	check(bits.LeadingZeros64(0x0000010000000000) == 23, "bits.LeadingZeros64")
	check(bits.TrailingZeros64(0x1000) == 12, "bits.TrailingZeros64")
	check(bits.RotateLeft64(1, 5) == 32, "bits.RotateLeft64")
	check(bits.ReverseBytes16(0x1234) == 0x3412, "bits.ReverseBytes16")
	check(bits.Len64(12345) == 14, "bits.Len64")

	// 3. unicode/utf8
	sUTF8 := "Go语言🚀"
	check(utf8.ValidString(sUTF8), "utf8.ValidString")
	check(utf8.RuneCountInString(sUTF8) == 5, "utf8.RuneCountInString")
	r0, sz0 := utf8.DecodeRuneInString("语A")
	check(r0 == '语' && sz0 == 3, "utf8.DecodeRuneInString")
	var encBuf [4]byte
	ew := utf8.EncodeRune(encBuf[:], '🚀')
	check(ew == 4 && string(encBuf[:ew]) == "🚀", "utf8.EncodeRune")

	// 4. unicode/utf16
	inRunes := []rune{'A', '中', '🚀'}
	u16 := utf16.Encode(inRunes)
	check(len(u16) == 4, "utf16.Encode surrogate length")
	dec := utf16.Decode(u16)
	check(len(dec) == 3 && dec[0] == 'A' && dec[1] == '中' && dec[2] == '🚀', "utf16.Decode roundtrip")

	// 5. errors
	e1 := errors.New("gantry-err-1")
	check(e1 != nil && e1.Error() == "gantry-err-1", "errors.New")

	// 6. strconv
	check(strconv.FormatBool(true) == "true" && strconv.FormatBool(false) == "false", "strconv.FormatBool")
	check(strconv.Itoa(12345) == "12345", "strconv.Itoa positive")
	check(strconv.Itoa(-987) == "-987", "strconv.Itoa negative")
	av, aerr := strconv.Atoi("4201")
	check(aerr == nil && av == 4201, "strconv.Atoi")
	check(strconv.FormatInt(255, 16) == "ff", "strconv.FormatInt")
	pv, perr := strconv.ParseInt("ff", 16, 64)
	check(perr == nil && pv == 255, "strconv.ParseInt")

	// 7. slices (Go 1.24 S ~[]E constraint inference!)
	nums := []int{42, 7, 19, 3, 25}
	slices.Sort(nums)
	check(nums[0] == 3 && nums[2] == 19 && nums[4] == 42, "slices.Sort")
	idx, found := slices.BinarySearch(nums, 19)
	check(found && idx == 2, "slices.BinarySearch")
	check(slices.Contains(nums, 25) && !slices.Contains(nums, 99), "slices.Contains")
	check(slices.Index(nums, 7) == 1, "slices.Index")
	check(slices.Min(nums) == 3 && slices.Max(nums) == 42, "slices.Min/Max")
	slices.Reverse(nums)
	check(nums[0] == 42 && nums[4] == 3, "slices.Reverse")

	// 8. maps (incl. Go 1.23+ range-over-func iterators!)
	m1 := map[string]int{"b": 2, "a": 1, "c": 3}
	m2 := map[string]int{"a": 1, "b": 2, "c": 3}
	check(maps.Equal(m1, m2), "maps.Equal")
	var mkeys []string
	for k := range maps.Keys(m1) {
		mkeys = append(mkeys, k)
	}
	slices.Sort(mkeys)
	check(len(mkeys) == 3 && mkeys[0] == "a" && mkeys[1] == "b" && mkeys[2] == "c", "maps.Keys")
	var mvals []int
	for v := range maps.Values(m1) {
		mvals = append(mvals, v)
	}
	slices.Sort(mvals)
	check(len(mvals) == 3 && mvals[0] == 1 && mvals[1] == 2 && mvals[2] == 3, "maps.Values")

	// 9. sort
	si := []int{15, 2, 9, 1}
	sort.Ints(si)
	check(sort.IntsAreSorted(si) && sort.SearchInts(si, 9) == 2, "sort.Ints")
	ss := []string{"zeta", "alpha", "mu"}
	sort.Strings(ss)
	check(ss[0] == "alpha" && ss[1] == "mu" && ss[2] == "zeta", "sort.Strings")

	// 10. strings
	check(strings.Contains("hello gantry", "gantry"), "strings.Contains")
	check(strings.Index("hello gantry", "gantry") == 6, "strings.Index")
	check(strings.HasPrefix("gantry.go", "gantry") && strings.HasSuffix("gantry.go", ".go"), "strings.Prefix/Suffix")
	check(strings.Count("ababa", "ab") == 2, "strings.Count")
	check(strings.Repeat("ab", 3) == "ababab", "strings.Repeat")
	check(strings.ToUpper("gantry") == "GANTRY" && strings.ToLower("TAUT") == "taut", "strings.ToUpper/Lower")
	check(strings.TrimSpace("  \t ok \n ") == "ok", "strings.TrimSpace")
	parts := strings.Split("a,b,c", ",")
	check(len(parts) == 3 && strings.Join(parts, "-") == "a-b-c", "strings.Split/Join")
	check(strings.ReplaceAll("foo-bar-foo", "foo", "baz") == "baz-bar-baz", "strings.ReplaceAll")
	var sb strings.Builder
	sb.WriteString("hi")
	sb.WriteByte('-')
	sb.WriteString("gantry")
	check(sb.String() == "hi-gantry", "strings.Builder")

	// 11. bytes
	ba := []byte("hello gantry")
	check(bytes.Contains(ba, []byte("gantry")) && bytes.Index(ba, []byte("gantry")) == 6, "bytes.Contains/Index")
	check(bytes.Equal([]byte("abc"), []byte("abc")) && !bytes.Equal([]byte("abc"), []byte("abd")), "bytes.Equal")
	check(string(bytes.Repeat([]byte("xy"), 3)) == "xyxyxy", "bytes.Repeat")
	var bbuf bytes.Buffer
	bbuf.WriteString("buf:")
	bbuf.WriteByte('!')
	check(bbuf.String() == "buf:!", "bytes.Buffer")

	// 12. io
	rdr := strings.NewReader("hello io world")
	all, rerr := io.ReadAll(rdr)
	check(rerr == nil && string(all) == "hello io world", "io.ReadAll")
	var one [1]byte
	_, eofErr := rdr.Read(one[:])
	check(eofErr == io.EOF, "io.EOF")
	var dst bytes.Buffer
	copied, cerr := io.Copy(&dst, strings.NewReader("copied-via-io"))
	check(cerr == nil && copied == 13 && dst.String() == "copied-via-io", "io.Copy")

	// 13. go/version
	check(version.IsValid("go1.24.0") && version.IsValid("go1.27.4"), "go/version.IsValid")
	check(version.Compare("go1.24", "go1.27") == -1 && version.Compare("go1.28", "go1.24") == 1, "go/version.Compare")
	check(version.Lang("go1.24.3") == "go1.24", "go/version.Lang")

	fmt.Println("PASS 12_goroot_stdlib_core: 13 untouched GOROOT packages verified")
}
