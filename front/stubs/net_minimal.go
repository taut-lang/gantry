package net

const (
	IPv4len = 4
	IPv6len = 16
)

type Addr interface {
	Network() string
	String() string
}
type Conn interface {
	Read(b []byte) (int, error)
	Write(b []byte) (int, error)
	Close() error
	LocalAddr() Addr
	RemoteAddr() Addr
}
type Listener interface {
	Accept() (Conn, error)
	Close() error
	Addr() Addr
}
type netStrErr string
func (e netStrErr) Error() string { return string(e) }
var ErrClosed error = netStrErr("use of closed network connection")
type tcpAddrRaw struct { s string }
func (a tcpAddrRaw) Network() string { return "tcp" }
func (a tcpAddrRaw) String() string { return a.s }
type TCPConn struct { fd int }
func (c *TCPConn) Read(b []byte) (int, error) {
	n := gantryNetRt.Read(c.fd, b)
	if n <= 0 { return 0, netStrErr("EOF") }
	return n, nil
}
func (c *TCPConn) Write(b []byte) (int, error) {
	n := gantryNetRt.Write(c.fd, b)
	if n < 0 { return 0, netStrErr("net.Conn.Write failed") }
	return n, nil
}
func (c *TCPConn) Close() error {
	if gantryNetRt.Close(c.fd) < 0 { return netStrErr("net.Conn.Close failed") }
	return nil
}
func (c *TCPConn) LocalAddr() Addr { return tcpAddrRaw{s: gantryNetRt.AddrStr(c.fd)} }
func (c *TCPConn) RemoteAddr() Addr { return tcpAddrRaw{s: gantryNetRt.AddrStr(c.fd)} }
type TCPListener struct { fd int }
func (l *TCPListener) Accept() (Conn, error) {
	cfd := gantryNetRt.Accept(l.fd)
	if cfd < 0 { return nil, netStrErr("net.Listener.Accept failed") }
	return &TCPConn{fd: cfd}, nil
}
func (l *TCPListener) Close() error {
	if gantryNetRt.Close(l.fd) < 0 { return netStrErr("net.Listener.Close failed") }
	return nil
}
func (l *TCPListener) Addr() Addr { return tcpAddrRaw{s: gantryNetRt.AddrStr(l.fd)} }
func Listen(network, address string) (Listener, error) {
	fd := gantryNetRt.Listen(address)
	if fd < 0 { return nil, netStrErr("net.Listen failed") }
	return &TCPListener{fd: fd}, nil
}
func Dial(network, address string) (Conn, error) {
	fd := gantryNetRt.Dial(address)
	if fd < 0 { return nil, netStrErr("net.Dial failed") }
	return &TCPConn{fd: fd}, nil
}
