package sync_compat_test

import (
	"sync"
	"testing"
)

func TestMutexRWMutexWaitGroupOnce(t *testing.T) {
	var mu sync.Mutex
	if !mu.TryLock() {
		t.Fatalf("TryLock failed on unlocked mutex")
	}
	if mu.TryLock() {
		t.Fatalf("TryLock succeeded on locked mutex")
	}
	mu.Unlock()

	var wg sync.WaitGroup
	var once sync.Once
	onceCnt := 0
	total := 0
	for w := 0; w < 4; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			once.Do(func() { onceCnt++ })
			for i := 0; i < 100; i++ {
				mu.Lock()
				total++
				mu.Unlock()
			}
		}()
	}
	wg.Wait()
	if total != 400 || onceCnt != 1 {
		t.Fatalf("got total=%d onceCnt=%d want 400 1", total, onceCnt)
	}
}

func TestCondPoolAndMap(t *testing.T) {
	var mu sync.Mutex
	cond := sync.NewCond(&mu)
	ready := false
	done := make(chan int, 2)
	for i := 0; i < 2; i++ {
		go func() {
			mu.Lock()
			for !ready {
				cond.Wait()
			}
			mu.Unlock()
			done <- 1
		}()
	}
	mu.Lock()
	ready = true
	cond.Broadcast()
	mu.Unlock()
	if <-done+<-done != 2 {
		t.Fatalf("cond broadcast waiters failed")
	}

	p := &sync.Pool{New: func() any { return 77 }}
	if v := p.Get().(int); v != 77 {
		t.Fatalf("Pool.Get empty got %d", v)
	}
	p.Put(99)
	if v := p.Get().(int); v != 99 {
		t.Fatalf("Pool.Get reused got %d", v)
	}

	var m sync.Map
	m.Store("k1", 10)
	if v, ok := m.Load("k1"); !ok || v.(int) != 10 {
		t.Fatalf("Map.Load got (%v, %v)", v, ok)
	}
	if prev, loaded := m.LoadOrStore("k1", 20); !loaded || prev.(int) != 10 {
		t.Fatalf("Map.LoadOrStore existing got (%v, %v)", prev, loaded)
	}
	if !m.CompareAndSwap("k1", 10, 30) {
		t.Fatalf("Map.CompareAndSwap failed")
	}
	sum := 0
	m.Range(func(k, v any) bool {
		sum += v.(int)
		return true
	})
	if sum != 30 {
		t.Fatalf("Map.Range sum=%d want 30", sum)
	}
}
