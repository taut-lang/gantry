package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"os"
	"strconv"
	"strings"
	"sync"
)

// Faithful Go implementation of the-benchmarker/web-frameworks HTTP/1.1 server
// + concurrent keep-alive client workload:
//   - GET  /                    -> 200 OK (empty body)
//   - GET  /user/:id            -> 200 OK (echoes :id param)
//   - POST /user                -> 200 OK (empty body)
//   - GET  /serialization       -> 200 OK JSON array serialization
//   - POST /deserialization     -> 200 OK JSON decode + checksum response
//
// Set WEB_FW_ADDR=127.0.0.1:3000 to run as a standalone HTTP/1.1 server;
// otherwise runs a self-contained concurrent keep-alive benchmark over loopback.

type routeKind int

const (
	routeNotFound routeKind = iota
	routeRoot
	routeUserGet
	routeUserPost
	routeSerialize
	routeDeserialize
)

type routeNode struct {
	segment string
	isParam bool
	getKind routeKind
	postKind routeKind
	staticChildren []*routeNode
	paramChild *routeNode
}

type radixRouter struct {
	root *routeNode
}

func newRadixRouter() *radixRouter {
	return &radixRouter{root: &routeNode{}}
}

func (rt *radixRouter) add(method, path string, kind routeKind) {
	cur := rt.root
	if path != "/" {
		p := path
		if len(p) > 0 && p[0] == '/' {
			p = p[1:]
		}
		for len(p) > 0 {
			slash := strings.IndexByte(p, '/')
			var seg string
			if slash < 0 {
				seg = p
				p = ""
			} else {
				seg = p[:slash]
				p = p[slash+1:]
			}
			if len(seg) > 0 && seg[0] == ':' {
				if cur.paramChild == nil {
					cur.paramChild = &routeNode{segment: seg[1:], isParam: true}
				}
				cur = cur.paramChild
			} else {
				var next *routeNode
				for _, ch := range cur.staticChildren {
					if ch.segment == seg {
						next = ch
						break
					}
				}
				if next == nil {
					next = &routeNode{segment: seg}
					cur.staticChildren = append(cur.staticChildren, next)
				}
				cur = next
			}
		}
	}
	if method == "GET" {
		cur.getKind = kind
	} else if method == "POST" {
		cur.postKind = kind
	}
}

func (rt *radixRouter) match(method, path string) (routeKind, string) {
	cur := rt.root
	var param string
	if path != "/" {
		p := path
		if len(p) > 0 && p[0] == '/' {
			p = p[1:]
		}
		for len(p) > 0 {
			slash := strings.IndexByte(p, '/')
			var seg string
			if slash < 0 {
				seg = p
				p = ""
			} else {
				seg = p[:slash]
				p = p[slash+1:]
			}
			var next *routeNode
			for _, ch := range cur.staticChildren {
				if ch.segment == seg {
					next = ch
					break
				}
			}
			if next != nil {
				cur = next
			} else if cur.paramChild != nil {
				param = seg
				cur = cur.paramChild
			} else {
				return routeNotFound, ""
			}
		}
	}
	if method == "GET" {
		return cur.getKind, param
	}
	if method == "POST" {
		return cur.postKind, param
	}
	return routeNotFound, ""
}

type serItem struct {
	ID   int    `json:"id"`
	Seed string `json:"seed"`
}

type deserReq struct {
	Items []serItem `json:"items"`
}

type deserResp struct {
	Count    int    `json:"count"`
	Checksum uint64 `json:"checksum"`
}

func buildRouter() *radixRouter {
	r := newRadixRouter()
	r.add("GET", "/", routeRoot)
	r.add("GET", "/user/:id", routeUserGet)
	r.add("POST", "/user", routeUserPost)
	r.add("GET", "/serialization", routeSerialize)
	r.add("POST", "/deserialization", routeDeserialize)
	return r
}

func parseContentLength(line string) int {
	colon := strings.IndexByte(line, ':')
	if colon < 0 {
		return -1
	}
	name := strings.TrimSpace(line[:colon])
	if !strings.EqualFold(name, "Content-Length") {
		return -1
	}
	val := strings.TrimSpace(line[colon+1:])
	n, err := strconv.Atoi(val)
	if err != nil || n < 0 {
		return -1
	}
	return n
}

func writeHTTPResponse(bw *bufio.Writer, status string, contentType string, body []byte, closeConn bool) error {
	bw.WriteString("HTTP/1.1 ")
	bw.WriteString(status)
	bw.WriteString("\r\nDate: Sun, 27 Dec 2026 00:00:00 GMT\r\n")
	if contentType != "" {
		bw.WriteString("Content-Type: ")
		bw.WriteString(contentType)
		bw.WriteString("\r\n")
	}
	bw.WriteString("Content-Length: ")
	bw.WriteString(strconv.Itoa(len(body)))
	if closeConn {
		bw.WriteString("\r\nConnection: close\r\n\r\n")
	} else {
		bw.WriteString("\r\nConnection: keep-alive\r\n\r\n")
	}
	if len(body) > 0 {
		bw.Write(body)
	}
	return bw.Flush()
}

func serveConn(c net.Conn, router *radixRouter) {
	defer c.Close()
	br := bufio.NewReaderSize(c, 4096)
	bw := bufio.NewWriterSize(c, 4096)
	var bodyBuf []byte

	for {
		reqLine, err := br.ReadString('\n')
		if err != nil {
			return
		}
		reqLine = strings.TrimRight(reqLine, "\r\n")
		if reqLine == "" {
			continue
		}
		sp1 := strings.IndexByte(reqLine, ' ')
		if sp1 <= 0 {
			_ = writeHTTPResponse(bw, "400 Bad Request", "", nil, true)
			return
		}
		method := reqLine[:sp1]
		rest := reqLine[sp1+1:]
		sp2 := strings.IndexByte(rest, ' ')
		if sp2 <= 0 {
			_ = writeHTTPResponse(bw, "400 Bad Request", "", nil, true)
			return
		}
		target := rest[:sp2]

		contentLen := 0
		closeConn := false
		for {
			hline, herr := br.ReadString('\n')
			if herr != nil {
				return
			}
			hline = strings.TrimRight(hline, "\r\n")
			if hline == "" {
				break
			}
			if cl := parseContentLength(hline); cl >= 0 {
				contentLen = cl
			} else if strings.HasPrefix(hline, "Connection:") || strings.HasPrefix(hline, "connection:") {
				if strings.Contains(hline, "close") {
					closeConn = true
				}
			}
		}

		if contentLen > 0 {
			if cap(bodyBuf) < contentLen {
				bodyBuf = make([]byte, contentLen)
			} else {
				bodyBuf = bodyBuf[:contentLen]
			}
			if _, rerr := io.ReadFull(br, bodyBuf); rerr != nil {
				return
			}
		} else {
			bodyBuf = bodyBuf[:0]
		}

		path := target
		query := ""
		if q := strings.IndexByte(target, '?'); q >= 0 {
			path = target[:q]
			query = target[q+1:]
		}

		kind, param := router.match(method, path)
		var werr error
		switch kind {
		case routeRoot:
			werr = writeHTTPResponse(bw, "200 OK", "", nil, closeConn)
		case routeUserGet:
			werr = writeHTTPResponse(bw, "200 OK", "text/plain", []byte(param), closeConn)
		case routeUserPost:
			werr = writeHTTPResponse(bw, "200 OK", "", nil, closeConn)
		case routeSerialize:
			seed := "abcdefgh"
			if strings.HasPrefix(query, "seed=") && len(query) > 5 {
				seed = query[5:]
			}
			items := make([]serItem, 16)
			for i := 0; i < len(items); i++ {
				items[i] = serItem{ID: i + 1, Seed: seed}
			}
			payload, merr := json.Marshal(items)
			if merr != nil {
				werr = writeHTTPResponse(bw, "500 Internal Server Error", "", nil, true)
			} else {
				werr = writeHTTPResponse(bw, "200 OK", "application/json", payload, closeConn)
			}
		case routeDeserialize:
			var req deserReq
			if uerr := json.Unmarshal(bodyBuf, &req); uerr != nil {
				werr = writeHTTPResponse(bw, "400 Bad Request", "", nil, closeConn)
			} else {
				var sum uint64
				for _, it := range req.Items {
					sum = sum*31 + uint64(it.ID) + uint64(len(it.Seed))
				}
				payload, merr := json.Marshal(deserResp{Count: len(req.Items), Checksum: sum})
				if merr != nil {
					werr = writeHTTPResponse(bw, "500 Internal Server Error", "", nil, true)
				} else {
					werr = writeHTTPResponse(bw, "200 OK", "application/json", payload, closeConn)
				}
			}
		default:
			werr = writeHTTPResponse(bw, "404 Not Found", "", nil, closeConn)
		}
		if werr != nil || closeConn {
			return
		}
	}
}

func fnvMix(h uint64, b []byte) uint64 {
	for i := 0; i < len(b); i++ {
		h ^= uint64(b[i])
		h *= 1099511628211
	}
	return h
}

func readHTTPResponse(br *bufio.Reader) (string, []byte, error) {
	statusLine, err := br.ReadString('\n')
	if err != nil {
		return "", nil, err
	}
	statusLine = strings.TrimRight(statusLine, "\r\n")
	cl := 0
	for {
		line, herr := br.ReadString('\n')
		if herr != nil {
			return "", nil, herr
		}
		line = strings.TrimRight(line, "\r\n")
		if line == "" {
			break
		}
		if n := parseContentLength(line); n >= 0 {
			cl = n
		}
	}
	body := make([]byte, cl)
	if cl > 0 {
		if _, rerr := io.ReadFull(br, body); rerr != nil {
			return "", nil, rerr
		}
	}
	return statusLine, body, nil
}

func main() {
	router := buildRouter()
	if addr := os.Getenv("WEB_FW_ADDR"); addr != "" {
		ln, err := net.Listen("tcp", addr)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		defer ln.Close()
		for {
			c, aerr := ln.Accept()
			if aerr != nil {
				continue
			}
			go serveConn(c, router)
		}
	}

	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err.Error())
	}
	defer ln.Close()
	addr := ln.Addr().String()

	const clients = 4
	const rounds = 200 // 5 routes per round * 200 rounds * 4 clients = 4,000 HTTP/1.1 requests
	var srvWg sync.WaitGroup
	srvWg.Add(clients)
	go func() {
		for i := 0; i < clients; i++ {
			c, aerr := ln.Accept()
			if aerr != nil {
				srvWg.Done()
				return
			}
			go func(conn net.Conn) {
				defer srvWg.Done()
				serveConn(conn, router)
			}(c)
		}
	}()

	reqRoot := []byte("GET / HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n")
	reqUserPost := []byte("POST /user HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
	reqSer := []byte("GET /serialization?seed=gantrygo HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n")
	deserBody := []byte(`{"items":[{"id":1,"seed":"alpha"},{"id":2,"seed":"beta"},{"id":3,"seed":"gamma"},{"id":4,"seed":"delta"}]}`)
	var deserReqBuf bytes.Buffer
	deserReqBuf.WriteString("POST /deserialization HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: ")
	deserReqBuf.WriteString(strconv.Itoa(len(deserBody)))
	deserReqBuf.WriteString("\r\nConnection: keep-alive\r\n\r\n")
	deserReqBuf.Write(deserBody)
	reqDeser := deserReqBuf.Bytes()

	hashes := make([]uint64, clients)
	var cliWg sync.WaitGroup
	for cid := 0; cid < clients; cid++ {
		cliWg.Add(1)
		go func(id int) {
			defer cliWg.Done()
			c, derr := net.Dial("tcp", addr)
			if derr != nil {
				panic(derr.Error())
			}
			defer c.Close()
			br := bufio.NewReaderSize(c, 4096)
			h := uint64(14695981039346656037)
			for r := 0; r < rounds; r++ {
				// 1. GET /
				if _, werr := c.Write(reqRoot); werr != nil {
					panic(werr.Error())
				}
				st, body, rerr := readHTTPResponse(br)
				if rerr != nil || st != "HTTP/1.1 200 OK" || len(body) != 0 {
					panic("bad GET /")
				}
				h = fnvMix(h, []byte(st))

				// 2. GET /user/:id
				uid := strconv.Itoa(10000000 + id*10000 + r)
				reqUserGet := "GET /user/" + uid + " HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n"
				if _, werr := c.Write([]byte(reqUserGet)); werr != nil {
					panic(werr.Error())
				}
				st, body, rerr = readHTTPResponse(br)
				if rerr != nil || st != "HTTP/1.1 200 OK" || string(body) != uid {
					panic("bad GET /user/:id")
				}
				h = fnvMix(h, body)

				// 3. POST /user
				if _, werr := c.Write(reqUserPost); werr != nil {
					panic(werr.Error())
				}
				st, body, rerr = readHTTPResponse(br)
				if rerr != nil || st != "HTTP/1.1 200 OK" || len(body) != 0 {
					panic("bad POST /user")
				}
				h = fnvMix(h, []byte(st))

				// 4. GET /serialization
				if _, werr := c.Write(reqSer); werr != nil {
					panic(werr.Error())
				}
				st, body, rerr = readHTTPResponse(br)
				if rerr != nil || st != "HTTP/1.1 200 OK" || len(body) < 100 {
					panic("bad GET /serialization")
				}
				h = fnvMix(h, body)

				// 5. POST /deserialization
				if _, werr := c.Write(reqDeser); werr != nil {
					panic(werr.Error())
				}
				st, body, rerr = readHTTPResponse(br)
				if rerr != nil || st != "HTTP/1.1 200 OK" || len(body) < 10 {
					panic("bad POST /deserialization")
				}
				h = fnvMix(h, body)
			}
			hashes[id] = h
		}(cid)
	}
	cliWg.Wait()
	srvWg.Wait()

	var total uint64 = 14695981039346656037
	for i := 0; i < clients; i++ {
		total ^= hashes[i]
		total *= 1099511628211
	}
	fmt.Println(total)
}
