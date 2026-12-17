package mail_test

import (
	"io"
	"net/mail"
	"strings"
	"testing"
)

func TestMailParseMessageAndAddress(t *testing.T) {
	addr, err := mail.ParseAddress("Alice Example <alice@example.com>")
	if err != nil || addr.Name != "Alice Example" || addr.Address != "alice@example.com" {
		t.Fatalf("ParseAddress: addr=%+v err=%v", addr, err)
	}
	raw := "From: Alice <alice@example.com>\r\nSubject: Gantry\r\n\r\nHello mail!"
	msg, err := mail.ReadMessage(strings.NewReader(raw))
	if err != nil {
		t.Fatalf("ReadMessage: %v", err)
	}
	if msg.Header.Get("Subject") != "Gantry" {
		t.Fatalf("Subject=%q", msg.Header.Get("Subject"))
	}
	body, err := io.ReadAll(msg.Body)
	if err != nil || string(body) != "Hello mail!" {
		t.Fatalf("body=%q err=%v", string(body), err)
	}
}
