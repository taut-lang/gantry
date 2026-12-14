package main

import (
	"net"
	"sync"
)

func handleConn(c net.Conn) {
	defer c.Close()
	buf := make([]byte, 256)
	resp := []byte("HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\npong")
	for {
		n, err := c.Read(buf)
		if err != nil || n <= 0 {
			return
		}
		_, werr := c.Write(resp)
		if werr != nil {
			return
		}
	}
}

func main() {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err.Error())
	}
	defer ln.Close()
	addr := ln.Addr().String()

	const clients = 4
	const reqsPerClient = 500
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
				handleConn(conn)
			}(c)
		}
	}()

	req := []byte("GET /ping HTTP/1.1\r\nHost: localhost\r\n\r\n")
	var cliWg sync.WaitGroup
	results := make([]uint64, clients)
	for cid := 0; cid < clients; cid++ {
		cliWg.Add(1)
		go func(idx int) {
			defer cliWg.Done()
			c, derr := net.Dial("tcp", addr)
			if derr != nil {
				panic(derr.Error())
			}
			defer c.Close()
			rbuf := make([]byte, 128)
			var acc uint64
			for r := 0; r < reqsPerClient; r++ {
				if _, werr := c.Write(req); werr != nil {
					panic(werr.Error())
				}
				n, rerr := c.Read(rbuf)
				if rerr != nil || n < 4 {
					panic("short read")
				}
				acc += uint64(n) + uint64(rbuf[n-1])
			}
			results[idx] = acc
		}(cid)
	}
	cliWg.Wait()
	srvWg.Wait()

	var total uint64
	for i := 0; i < clients; i++ {
		total += results[i]
	}
	println(total)
}
