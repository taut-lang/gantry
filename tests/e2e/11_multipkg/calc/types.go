package calc

const DefaultStep = 7

type Counter struct {
	Base int
	Step int
}

func (c *Counter) Advance(n int) int {
	c.Base += c.Step * n
	return c.Base
}
