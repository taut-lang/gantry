package url_test

import (
	"net/url"
	"testing"
)

func TestURLParseAndQuery(t *testing.T) {
	u, err := url.Parse("https://example.com:8443/v1/items?a=1&b=hello+world#top")
	if err != nil {
		t.Fatalf("Parse: %v", err)
	}
	if u.Scheme != "https" || u.Hostname() != "example.com" || u.Port() != "8443" || u.Path != "/v1/items" || u.Fragment != "top" {
		t.Fatalf("unexpected URL parts: %+v", u)
	}
	q := u.Query()
	if q.Get("a") != "1" || q.Get("b") != "hello world" {
		t.Fatalf("unexpected query: %v", q)
	}
}
