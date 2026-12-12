package main

import (
	"fmt"
	"unicode"
)

func init() {
	initLog = append(initLog, "main_1")
}

func init() {
	initLog = append(initLog, "main_2")
}

func must(cond bool, msg string) {
	if !cond {
		fmt.Println("14_rodata_tables_unicode FAILED:", msg)
		panic("14_rodata_tables_unicode FAILED: " + msg)
	}
}

func main() {
	// 1. Verify multi-file + multi-init lexical execution order!
	must(len(initLog) == 3, "initLog len")
	must(initLog[0] == "init_order" && initLog[1] == "main_1" && initLog[2] == "main_2", "init execution order")

	// 2. Verify user static `.rodata` POD array & struct slice tables
	must(hexNibbleTable['0'] == 0 && hexNibbleTable['9'] == 9, "hexNibbleTable digits")
	must(hexNibbleTable['a'] == 10 && hexNibbleTable['F'] == 15, "hexNibbleTable hex")
	must(len(codeEntryTable) == 4 && codeEntryTable[3].Lo == 0x4E00 && codeEntryTable[3].Weight == 100, "codeEntryTable")

	// 3. Verify untouched GOROOT `unicode` (all 5 files incl. 10,249-line `tables.go`!)
	must(unicode.IsLetter('A') && unicode.IsLetter('中') && !unicode.IsLetter('7'), "unicode.IsLetter")
	must(unicode.IsDigit('9') && !unicode.IsDigit('a'), "unicode.IsDigit")
	must(unicode.IsUpper('Z') && !unicode.IsUpper('z'), "unicode.IsUpper")
	must(unicode.IsLower('z') && !unicode.IsLower('Z'), "unicode.IsLower")
	must(unicode.ToUpper('a') == 'A' && unicode.ToUpper('ω') == 'Ω', "unicode.ToUpper ASCII+Greek")
	must(unicode.ToLower('Z') == 'z' && unicode.ToLower('Ω') == 'ω', "unicode.ToLower ASCII+Greek")
	must(unicode.Is(unicode.Han, '中') && !unicode.Is(unicode.Han, 'A'), "unicode.Han")
	must(unicode.Is(unicode.Greek, 'Ω') && !unicode.Is(unicode.Greek, '中'), "unicode.Greek")
	must(unicode.Is(unicode.Categories["Nd"], '7'), "unicode.Categories[Nd]")
	must(unicode.Is(unicode.Categories["Lu"], 'Z'), "unicode.Categories[Lu]")
	must(unicode.SimpleFold('K') == 'k' && unicode.SimpleFold('k') == '\u212a' && unicode.SimpleFold('a') == 'A', "unicode.SimpleFold")

	fmt.Println("PASS 14_rodata_tables_unicode: unicode tables.go + rodata + init DAG verified")
}
