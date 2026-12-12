//go:build plan9

package main

// Excluded on darwin/linux/windows by `//go:build plan9`!
func combine(x, y int) int {
	return -999999
}
