package main

// MUST FAIL COMPILE on macOS/Linux with E_STDCALL_NON_WINDOWS,
// and MUST PASS `gantry check --target windows-amd64`!
//go:linkname winGetTickCount stdcall.GetTickCount
func winGetTickCount() uint32

func main() {
	_ = winGetTickCount()
}
