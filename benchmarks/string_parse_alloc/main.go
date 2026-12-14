package main

import (
	"strconv"
	"strings"
)

type Entry struct {
	Key string
	Val int64
}

func parseLine(s string) Entry {
	eq := strings.IndexByte(s, '=')
	if eq < 0 {
		return Entry{Key: s, Val: 0}
	}
	k := s[:eq]
	v, _ := strconv.ParseInt(s[eq+1:], 10, 64)
	return Entry{Key: k, Val: v}
}

func main() {
	var b strings.Builder
	b.Grow(256)
	var sum uint64
	for i := 0; i < 100000; i++ {
		b.Reset()
		b.WriteString("item_")
		b.WriteString(strconv.Itoa(i & 1023))
		b.WriteByte('=')
		b.WriteString(strconv.Itoa(i*7 - 12345))
		line := b.String()
		e := parseLine(line)
		sum = sum*31 + uint64(len(e.Key)) + uint64(e.Val)
	}
	println(sum)
}
