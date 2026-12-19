package iter

type Seq[V any] func(yield func(V) bool)

type Seq2[K, V any] func(yield func(K, V) bool)

func Pull[V any](seq Seq[V]) (next func() (V, bool), stop func()) {
	var pull struct {
		v          V
		ok         bool
		done       bool
		started    bool
		yieldNext  bool
		seqDone    bool
		panicValue any
	}
	reqCh := make(chan bool)
	respCh := make(chan bool)
	next = func() (V, bool) {
		var zero V
		if pull.done {
			return zero, false
		}
		if pull.yieldNext {
			panic("iter.Pull: next called again before yield")
		}
		pull.yieldNext = true
		if !pull.started {
			pull.started = true
			go func() {
				yield := func(v1 V) bool {
					if pull.done {
						return false
					}
					if !pull.yieldNext {
						panic("iter.Pull: yield called again before next")
					}
					pull.yieldNext = false
					pull.v = v1
					pull.ok = true
					respCh <- true
					keep := <-reqCh
					return keep && !pull.done
				}
				func() {
					defer func() {
						if p := recover(); p != nil {
							pull.panicValue = p
						}
						var v0 V
						if !pull.seqDone {
							pull.v = v0
							pull.ok = false
						}
						pull.done = true
						pull.yieldNext = false
					}()
					seq(yield)
					var v0 V
					pull.v = v0
					pull.ok = false
					pull.seqDone = true
				}()
				respCh <- false
			}()
		} else {
			reqCh <- true
		}
		<-respCh
		if pull.panicValue != nil {
			p := pull.panicValue
			pull.panicValue = nil
			panic(p)
		}
		return pull.v, pull.ok
	}
	stop = func() {
		if pull.done {
			return
		}
		pull.done = true
		if !pull.started {
			return
		}
		reqCh <- false
		<-respCh
		if pull.panicValue != nil {
			p := pull.panicValue
			pull.panicValue = nil
			panic(p)
		}
	}
	return next, stop
}

func Pull2[K, V any](seq Seq2[K, V]) (next func() (K, V, bool), stop func()) {
	var pull struct {
		k          K
		v          V
		ok         bool
		done       bool
		started    bool
		yieldNext  bool
		seqDone    bool
		panicValue any
	}
	reqCh := make(chan bool)
	respCh := make(chan bool)
	next = func() (K, V, bool) {
		var zeroK K
		var zeroV V
		if pull.done {
			return zeroK, zeroV, false
		}
		if pull.yieldNext {
			panic("iter.Pull2: next called again before yield")
		}
		pull.yieldNext = true
		if !pull.started {
			pull.started = true
			go func() {
				yield := func(k1 K, v1 V) bool {
					if pull.done {
						return false
					}
					if !pull.yieldNext {
						panic("iter.Pull2: yield called again before next")
					}
					pull.yieldNext = false
					pull.k = k1
					pull.v = v1
					pull.ok = true
					respCh <- true
					keep := <-reqCh
					return keep && !pull.done
				}
				func() {
					defer func() {
						if p := recover(); p != nil {
							pull.panicValue = p
						}
						var k0 K
						var v0 V
						if !pull.seqDone {
							pull.k = k0
							pull.v = v0
							pull.ok = false
						}
						pull.done = true
						pull.yieldNext = false
					}()
					seq(yield)
					var k0 K
					var v0 V
					pull.k = k0
					pull.v = v0
					pull.ok = false
					pull.seqDone = true
				}()
				respCh <- false
			}()
		} else {
			reqCh <- true
		}
		<-respCh
		if pull.panicValue != nil {
			p := pull.panicValue
			pull.panicValue = nil
			panic(p)
		}
		return pull.k, pull.v, pull.ok
	}
	stop = func() {
		if pull.done {
			return
		}
		pull.done = true
		if !pull.started {
			return
		}
		reqCh <- false
		<-respCh
		if pull.panicValue != nil {
			p := pull.panicValue
			pull.panicValue = nil
			panic(p)
		}
	}
	return next, stop
}
