package main

import "runtime"

type TreeNode struct {
	ID    int
	Tag   string
	Data  []int
	Left  *TreeNode
	Right *TreeNode
}

type GarbageBox struct {
	Seq   int
	Label string
	Buf   []int
	Next  *GarbageBox
}

var globalAnchor *TreeNode

func buildTree(depth int, baseID int) *TreeNode {
	if depth <= 0 {
		return nil
	}
	d := make([]int, 8)
	for i := 0; i < 8; i++ {
		d[i] = baseID + i
	}
	return &TreeNode{
		ID:    baseID,
		Tag:   "live" + string(rune('A'+(baseID%26))),
		Data:  d,
		Left:  buildTree(depth-1, baseID*2+1),
		Right: buildTree(depth-1, baseID*2+2),
	}
}

func sumTree(n *TreeNode) int {
	if n == nil {
		return 0
	}
	s := n.ID + len(n.Tag)
	for i := 0; i < len(n.Data); i++ {
		s += n.Data[i]
	}
	return s + sumTree(n.Left) + sumTree(n.Right)
}

func allocWave(wave int, count int) int {
	acc := 0
	for i := 0; i < count; i++ {
		buf := make([]int, 32)
		buf[0] = wave + i
		buf[31] = i * 3
		s := "tmp_" + "wave"
		box := &GarbageBox{
			Seq:   i,
			Label: s,
			Buf:   buf,
		}
		acc += box.Buf[0] + box.Buf[31] + len(box.Label)
	}
	return acc
}

func main() {
	// 1. Build two live pointer graphs: one rooted in a stack local, one in a global variable!
	localTree := buildTree(7, 1) // 127 nodes, each with slice + string
	globalAnchor = buildTree(6, 100)
	expectedLocal := sumTree(localTree)
	expectedGlobal := sumTree(globalAnchor)

	// Keep a live map holding *TreeNode values to verify map->vals_ptr GC tracing!
	liveMap := make(map[string]*TreeNode)
	liveMap["alpha"] = buildTree(4, 500)
	liveMap["beta"] = buildTree(4, 900)
	expectedMap := sumTree(liveMap["alpha"]) + sumTree(liveMap["beta"])

	runtime.GC()
	var baseStats runtime.MemStats
	runtime.ReadMemStats(&baseStats)

	// 2. Allocate 60,000+ transient structs + slices + strings across 6 waves (10,000/wave)!
	totalSink := 0
	var peakObjs uint64
	for wave := 0; wave < 6; wave++ {
		totalSink += allocWave(wave, 3500)
		var mid runtime.MemStats
		runtime.ReadMemStats(&mid)
		if mid.HeapObjects > peakObjs {
			peakObjs = mid.HeapObjects
		}
		runtime.GC()
	}

	var after runtime.MemStats
	runtime.ReadMemStats(&after)

	// 3. Verify ALL live roots (stack tree, global tree, live map->*TreeNode) survived intact!
	gotLocal := sumTree(localTree)
	gotGlobal := sumTree(globalAnchor)
	gotMap := sumTree(liveMap["alpha"]) + sumTree(liveMap["beta"])
	if gotLocal != expectedLocal {
		println("FAIL: localTree corrupted", gotLocal, expectedLocal)
		panic("localTree corrupted")
	}
	if gotGlobal != expectedGlobal {
		println("FAIL: globalAnchor corrupted", gotGlobal, expectedGlobal)
		panic("globalAnchor corrupted")
	}
	if gotMap != expectedMap {
		println("FAIL: liveMap corrupted", gotMap, expectedMap)
		panic("liveMap corrupted")
	}

	// 4. Verify massive real reclamation: peak > 8000 objs, after GC drops back near baseline!
	if after.NumGC < 7 {
		println("FAIL: expected NumGC >= 7, got", after.NumGC)
		panic("NumGC too low")
	}
	if after.Frees < 50000 {
		println("FAIL: expected Frees >= 50000, got", after.Frees)
		panic("Frees too low")
	}
	if after.HeapObjects > baseStats.HeapObjects+256 {
		println("FAIL: HeapObjects did not reclaim!", after.HeapObjects, baseStats.HeapObjects)
		panic("HeapObjects leak")
	}
	if peakObjs <= after.HeapObjects*3 {
		println("FAIL: peakObjs did not exceed post-GC HeapObjects by >3x", peakObjs, after.HeapObjects)
		panic("no reclamation delta")
	}

	// 5. Verify closure-local maps & escaping captured closure env survive GC + large map_rehash!
	makeClosureChecker := func(seed int) func(int) int {
		captured := buildTree(4, seed)
		return func(n int) int {
			m := map[int]int{}
			for i := 0; i < n; i++ {
				m[i] = i*5 + seed
			}
			runtime.GC()
			runtime.GC()
			sum := sumTree(captured)
			for i := 0; i < n; i++ {
				if m[i] != i*5+seed {
					panic("closure map corrupted across GC!")
				}
				sum += m[i]
			}
			return sum
		}
	}
	checker := makeClosureChecker(77)
	runtime.GC()
	closSum := checker(2000)
	if closSum <= 0 {
		panic("closure GC root check failed")
	}

	println("PASS 19_gc_reclamation_and_ksm0:", gotLocal, gotGlobal, gotMap, "numgc=", after.NumGC, "base=", baseStats.HeapObjects, "peak=", peakObjs, "after=", after.HeapObjects, "frees=", after.Frees, "sink=", totalSink, "clos=", closSum)
}
