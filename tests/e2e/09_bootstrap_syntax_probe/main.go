// Stage-0 -> Stage-1 Bootstrap Probe: mirrors Go official `cmd/compile/internal/syntax` idioms
// (iota token tables, interfaces, embedded PosBase, struct tags, type switches, generics).
package syntax

type Token uint

type token = Token

const (
	_ token = iota
	_EOF
	_Name
	_Literal
	_Operator
	_AssignOp
	_IncOp
	_Assign
	_Define
	_Arrow
	_Star
)

type Pos struct {
	Line uint32
	Col  uint32
}

type node struct {
	pos Pos
}

func (n *node) Pos() Pos {
	return n.pos
}

type Expr interface {
	Pos() Pos
}

type Name struct {
	node
	Value string
}

type BasicLit struct {
	node
	Value string
	Kind  int
}

func InspectExpr(e Expr) int {
	switch x := e.(type) {
	case *Name:
		return len(x.Value)
	case *BasicLit:
		return x.Kind
	default:
		return 0
	}
}
