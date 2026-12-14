package html_test

import (
	"html"
	"testing"
)

func TestHTMLCore(t *testing.T) {
	in := `<script>"a & b"</script>`
	esc := html.EscapeString(in)
	if esc != "&lt;script&gt;&#34;a &amp; b&#34;&lt;/script&gt;" {
		t.Fatalf("EscapeString = %q", esc)
	}
	if html.UnescapeString(esc) != in {
		t.Fatalf("UnescapeString roundtrip failed")
	}
	if html.UnescapeString("&copy; &#65; &#x42;") != "\u00a9 A B" {
		t.Fatal("UnescapeString entities failed")
	}
}
