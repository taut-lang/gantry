package bufio_test

import (
	"bufio"
	"bytes"
	"strings"
	"testing"
)

func TestBufioCore(t *testing.T) {
	r := bufio.NewReader(strings.NewReader("alpha\nbeta\ngamma\n"))
	line, err := r.ReadString('\n')
	if err != nil || line != "alpha\n" {
		t.Fatalf("ReadString = %q, %v", line, err)
	}
	sc := bufio.NewScanner(strings.NewReader("one two three"))
	sc.Split(bufio.ScanWords)
	var words []string
	for sc.Scan() {
		words = append(words, sc.Text())
	}
	if len(words) != 3 || words[0] != "one" || words[2] != "three" {
		t.Fatalf("Scanner = %v", words)
	}
	var out bytes.Buffer
	w := bufio.NewWriter(&out)
	w.WriteString("buffered-ok")
	if err := w.Flush(); err != nil || out.String() != "buffered-ok" {
		t.Fatalf("Writer = %q, %v", out.String(), err)
	}
}
