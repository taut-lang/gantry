package regexp_test

import (
	"regexp"
	"testing"
)

func TestRegexpCompileAndReplace(t *testing.T) {
	re := regexp.MustCompile(`([a-z]+)=([0-9]+)`)
	m := re.FindStringSubmatch("id=42 ok=1")
	if len(m) != 3 || m[1] != "id" || m[2] != "42" {
		t.Fatalf("FindStringSubmatch=%v", m)
	}
	all := re.FindAllString("a=1 b=2 c=3", -1)
	if len(all) != 3 || all[2] != "c=3" {
		t.Fatalf("FindAllString=%v", all)
	}
	rep := re.ReplaceAllString("x=7 y=9", "$1:$2")
	if rep != "x:7 y:9" {
		t.Fatalf("ReplaceAllString=%q", rep)
	}
}
