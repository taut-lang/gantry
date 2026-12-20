package testing

import "fmt"
import "os"
import "runtime"
import _ "unsafe"

type TB interface {
	Cleanup(f func())
	Error(args ...any)
	Errorf(format string, args ...any)
	Fail()
	FailNow()
	Failed() bool
	Fatal(args ...any)
	Fatalf(format string, args ...any)
	Helper()
	Log(args ...any)
	Logf(format string, args ...any)
	Name() string
	Setenv(key, value string)
	Skip(args ...any)
	SkipNow()
	Skipf(format string, args ...any)
	Skipped() bool
	TempDir() string
}

type InternalTest struct {
	Name string
	F    func(*T)
}

type T struct {
	name        string
	failed      bool
	skipped     bool
	aborted     bool
	verbose     bool
	runPat      string
	artifactDir string
	cleanups    []func()
	logs        []string
}

type testWriter struct{ t *T }
func (w testWriter) Write(p []byte) (int, error) { return len(p), nil }

type testContext struct{}
func (testContext) Deadline() (int64, bool) { return 0, false }
func (testContext) Done() <-chan struct{} { return nil }
func (testContext) Err() error { return nil }
func (testContext) Value(key any) any { return nil }

type B struct {
	T
	N            int
	bytes        int64
	reportAllocs bool
	loopIdx      int
}

type F struct {
	T
}

func (f *F) Add(args ...any) {}
func (f *F) Fuzz(ff any) {}

type BenchmarkResult struct {
	N         int
	T         int64
	Bytes     int64
	MemAllocs uint64
	MemBytes  uint64
	Extra     map[string]float64
}

func (r BenchmarkResult) NsPerOp() int64 {
	if r.N <= 0 { return 0 }
	return r.T / int64(r.N)
}
func (r BenchmarkResult) AllocsPerOp() int64 {
	if r.N <= 0 { return 0 }
	return int64(r.MemAllocs) / int64(r.N)
}
func (r BenchmarkResult) AllocedBytesPerOp() int64 {
	if r.N <= 0 { return 0 }
	return int64(r.MemBytes) / int64(r.N)
}
func (r BenchmarkResult) MemString() string {
	return fmt.Sprintf("%d B/op %d allocs/op", r.AllocedBytesPerOp(), r.AllocsPerOp())
}
func (r BenchmarkResult) String() string {
	return fmt.Sprintf("%d\t%d ns/op\t%s", r.N, r.NsPerOp(), r.MemString())
}

func Benchmark(f func(b *B)) BenchmarkResult {
	b := &B{N: 1}
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	f(b)
	runtime.ReadMemStats(&after)
	var ma, mb uint64
	if after.Mallocs > before.Mallocs { ma = after.Mallocs - before.Mallocs }
	if after.TotalAlloc > before.TotalAlloc { mb = after.TotalAlloc - before.TotalAlloc }
	return BenchmarkResult{N: b.N, T: 1, Bytes: b.bytes, MemAllocs: ma, MemBytes: mb}
}

type InternalBenchmark struct {
	Name string
	F    func(b *B)
}
type InternalExample struct {
	Name      string
	F         func()
	Output    string
	Unordered bool
}
type InternalFuzzTarget struct {
	Name string
	Fn   func(f *F)
}
type CoverBlock struct {
	Line0 uint32
	Col0  uint16
	Line1 uint32
	Col1  uint16
	Stmts uint16
}
type Cover struct {
	Mode            string
	Counters        map[string][]uint32
	Blocks          map[string][]CoverBlock
	CoveredPackages string
}
var registeredCover Cover
func RegisterCover(c Cover) { registeredCover = c }
func Coverage() float64 { return 0 }
func CoverMode() string { return registeredCover.Mode }
func Init() {}
func RunTests(matchString func(pat, str string) (bool, error), tests []InternalTest) bool { return true }
func RunBenchmarks(matchString func(pat, str string) (bool, error), benchmarks []InternalBenchmark) {}
func RunExamples(matchString func(pat, str string) (bool, error), examples []InternalExample) bool { return true }
func Main(matchString func(pat, str string) (bool, error), tests []InternalTest, benchmarks []InternalBenchmark, examples []InternalExample) {}

type PB struct {
	done bool
}

func (pb *PB) Next() bool { if pb.done { return false }; pb.done = true; return true }
func (b *B) ResetTimer() {}
func (b *B) StartTimer() {}
func (b *B) StopTimer() {}
func (b *B) ReportAllocs() { b.reportAllocs = true }
func (b *B) SetBytes(n int64) { b.bytes = n }
func (b *B) ReportMetric(n float64, unit string) {}
func (b *B) Loop() bool { if b.loopIdx >= b.N { return false }; b.loopIdx++; return true }
func (b *B) Run(name string, f func(*B)) bool { sub := &B{N: 1}; sub.name = b.name + "/" + name; f(sub); return !sub.failed }
func (b *B) RunParallel(body func(*PB)) { pb := &PB{}; body(pb) }

type M struct {
	tests   []InternalTest
	verbose bool
	runPat  string
}

func Short() bool { return false }
func Verbose() bool { return os.Getenv("GANTRY_TEST_VERBOSE") == "1" }
func Testing() bool { return true }
func AllocsPerRun(runs int, f func()) float64 {
	if runs <= 0 { return 0 }
	f()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	for i := 0; i < runs; i++ {
		f()
	}
	runtime.ReadMemStats(&after)
	if after.Mallocs <= before.Mallocs { return 0 }
	return float64(after.Mallocs-before.Mallocs) / float64(runs)
}

func (t *T) Helper() {}
func (t *T) Parallel() {}
func (t *T) Attr(key, value string) {}
func (t *T) Output() testWriter { return testWriter{t: t} }
func (t *T) Context() *testContext { return &testContext{} }
func (t *T) Deadline() (int64, bool) { return 0, false }
func (t *T) ArtifactDir() string {
	if t.artifactDir == "" { t.artifactDir = t.TempDir() }
	return t.artifactDir
}
func (t *T) Chdir(dir string) {
	old, err := os.Getwd()
	if err != nil { t.Fatalf("Chdir: %v", err) }
	if err := os.Chdir(dir); err != nil { t.Fatalf("Chdir: %v", err) }
	t.Cleanup(func() { os.Chdir(old) })
}
func (t *T) Setenv(key, value string) {
	prev, had := os.LookupEnv(key)
	if err := os.Setenv(key, value); err != nil { t.Fatalf("Setenv: %v", err) }
	t.Cleanup(func() {
		if had { os.Setenv(key, prev) } else { os.Unsetenv(key) }
	})
}
func (t *T) Name() string { return t.name }
func (t *T) Failed() bool { return t.failed }
func (t *T) Skipped() bool { return t.skipped }
func (t *T) Fail() { t.failed = true }
func (t *T) FailNow() { t.failed = true; t.aborted = true; panic("gantry:failnow") }
func (t *T) SkipNow() { t.skipped = true; t.aborted = true; panic("gantry:skipnow") }
func (t *T) Cleanup(f func()) { t.cleanups = append(t.cleanups, f) }
func (t *T) Log(args ...any) { t.logs = append(t.logs, fmt.Sprint(args...)) }
func (t *T) Logf(format string, args ...any) { t.logs = append(t.logs, fmt.Sprintf(format, args...)) }
func (t *T) Error(args ...any) { t.logs = append(t.logs, fmt.Sprint(args...)); t.Fail() }
func (t *T) Errorf(format string, args ...any) { t.logs = append(t.logs, fmt.Sprintf(format, args...)); t.Fail() }
func (t *T) Fatal(args ...any) { t.logs = append(t.logs, fmt.Sprint(args...)); t.FailNow() }
func (t *T) Fatalf(format string, args ...any) { t.logs = append(t.logs, fmt.Sprintf(format, args...)); t.FailNow() }
func (t *T) Skip(args ...any) { t.logs = append(t.logs, fmt.Sprint(args...)); t.SkipNow() }
func (t *T) Skipf(format string, args ...any) { t.logs = append(t.logs, fmt.Sprintf(format, args...)); t.SkipNow() }

func (t *T) TempDir() string {
	dir, err := os.MkdirTemp("", "gantry-test")
	if err != nil {
		t.Fatalf("TempDir: %v", err)
	}
	t.Cleanup(func() {
		os.RemoveAll(dir)
	})
	return dir
}

func (t *T) runCleanups() {
	for i := len(t.cleanups) - 1; i >= 0; i-- {
		cb := t.cleanups[i]
		cb()
	}
}

func (t *T) flushLogs() {
	for i := 0; i < len(t.logs); i++ {
		fmt.Printf("    %s: %s\n", t.name, t.logs[i])
	}
}

func runOneTest(t *T, fn func(*T)) {
	defer func() {
		if r := recover(); r != nil {
			if !t.aborted {
				t.failed = true
				t.logs = append(t.logs, fmt.Sprintf("PANIC: %v", r))
			}
		}
		t.runCleanups()
	}()
	fn(t)
}

//go:linkname testingSynctestTest testing/synctest.testingSynctestTest
func testingSynctestTest(t *T, f func(*T)) bool {
	bubbleT := &T{name: t.name, verbose: t.verbose, runPat: t.runPat}
	runOneTest(bubbleT, f)
	for i := 0; i < len(bubbleT.logs); i++ {
		t.logs = append(t.logs, bubbleT.logs[i])
	}
	if bubbleT.failed {
		t.failed = true
		return false
	}
	if bubbleT.skipped {
		t.skipped = true
	}
	return true
}

func strContains(hay, needle string) bool {
	if len(needle) == 0 { return true }
	if len(needle) > len(hay) { return false }
	for i := 0; i <= len(hay)-len(needle); i++ {
		ok := true
		for j := 0; j < len(needle); j++ {
			if hay[i+j] != needle[j] { ok = false; break }
		}
		if ok { return true }
	}
	return false
}

func matchSinglePat(name, pat string) bool {
	if len(pat) == 0 { return true }
	startAnchor := false
	endAnchor := false
	p := pat
	if len(p) > 0 && p[0] == '^' { startAnchor = true; p = p[1:] }
	if len(p) > 0 && p[len(p)-1] == '$' { endAnchor = true; p = p[:len(p)-1] }
	if startAnchor && endAnchor { return name == p }
	if startAnchor { return len(name) >= len(p) && name[:len(p)] == p }
	if endAnchor { return len(name) >= len(p) && name[len(name)-len(p):] == p }
	return strContains(name, p)
}

func matchRunPat(name, pat string) bool {
	if len(pat) == 0 { return true }
	start := 0
	for i := 0; i <= len(pat); i++ {
		if i == len(pat) || pat[i] == '|' {
			if matchSinglePat(name, pat[start:i]) { return true }
			start = i + 1
		}
	}
	return false
}

func (t *T) Run(name string, f func(*T)) bool {
	full := t.name + "/" + name
	sub := &T{name: full, verbose: t.verbose, runPat: t.runPat}
	if t.verbose {
		fmt.Printf("=== RUN   %s\n", full)
	}
	runOneTest(sub, f)
	if sub.failed {
		t.failed = true
		sub.flushLogs()
		fmt.Printf("    --- FAIL: %s\n", full)
	} else if sub.skipped {
		if t.verbose {
			sub.flushLogs()
			fmt.Printf("    --- SKIP: %s\n", full)
		}
	} else if t.verbose {
		sub.flushLogs()
		fmt.Printf("    --- PASS: %s\n", full)
	}
	return !sub.failed
}

func MainStart(tests []InternalTest) *M {
	verb := os.Getenv("GANTRY_TEST_VERBOSE") == "1"
	rpat := os.Getenv("GANTRY_TEST_RUN")
	hasRunArg := false
	hasVerbArg := false
	for i := 1; i < len(os.Args); i++ {
		a := os.Args[i]
		if a == "-test.v" || a == "-test.v=true" { verb = true; hasVerbArg = true }
		if len(a) > 10 && a[:10] == "-test.run=" { rpat = a[10:]; hasRunArg = true }
		if a == "-test.run" && i+1 < len(os.Args) { i++; rpat = os.Args[i]; hasRunArg = true }
	}
	if hasRunArg && !hasVerbArg { verb = false }
	return &M{
		tests:   tests,
		verbose: verb,
		runPat:  rpat,
	}
}

func (m *M) Run() int {
	failedCount := 0
	for i := 0; i < len(m.tests); i++ {
		tc := m.tests[i]
		if !matchRunPat(tc.Name, m.runPat) { continue }
		t := &T{name: tc.Name, verbose: m.verbose, runPat: m.runPat}
		if m.verbose {
			fmt.Printf("=== RUN   %s\n", tc.Name)
		}
		runOneTest(t, tc.F)
		if t.failed {
			failedCount++
			t.flushLogs()
			fmt.Printf("--- FAIL: %s\n", tc.Name)
		} else if t.skipped {
			if m.verbose {
				t.flushLogs()
				fmt.Printf("--- SKIP: %s\n", tc.Name)
			}
		} else if m.verbose {
			t.flushLogs()
			fmt.Printf("--- PASS: %s\n", tc.Name)
		}
	}
	if failedCount > 0 {
		fmt.Println("FAIL")
		return 1
	}
	fmt.Println("PASS")
	return 0
}
