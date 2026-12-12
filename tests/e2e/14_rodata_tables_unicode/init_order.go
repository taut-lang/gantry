package main

var initLog []string

func init() {
	initLog = append(initLog, "init_order")
}

// Large static POD lookup tables lowered directly to `.rodata` (0 runtime init stores!)
var hexNibbleTable = [256]uint8{
	'0': 0, '1': 1, '2': 2, '3': 3, '4': 4,
	'5': 5, '6': 6, '7': 7, '8': 8, '9': 9,
	'a': 10, 'b': 11, 'c': 12, 'd': 13, 'e': 14, 'f': 15,
	'A': 10, 'B': 11, 'C': 12, 'D': 13, 'E': 14, 'F': 15,
}

type CodeEntry struct {
	Lo     uint32
	Hi     uint32
	Weight uint16
	Flags  uint16
}

var codeEntryTable = []CodeEntry{
	{Lo: 0x0030, Hi: 0x0039, Weight: 10, Flags: 1},
	{Lo: 0x0041, Hi: 0x005A, Weight: 26, Flags: 2},
	{Lo: 0x0061, Hi: 0x007A, Weight: 26, Flags: 4},
	{Lo: 0x4E00, Hi: 0x9FFF, Weight: 100, Flags: 8},
}
