package main

import (
	"fmt"
	"math"
)

// Sweet-class `fogleman-fauxgl` 3D software triangle rasterizer & Phong Z-buffer renderer.
// Exercises strict IEEE-754 float64 vector/matrix math, `math.Sqrt`, struct value methods,
// barycentric edge functions, and tight framebuffer/Z-buffer inner loops.

type vec3 struct {
	x, y, z float64
}

func (a vec3) add(b vec3) vec3 { return vec3{a.x + b.x, a.y + b.y, a.z + b.z} }
func (a vec3) sub(b vec3) vec3 { return vec3{a.x - b.x, a.y - b.y, a.z - b.z} }
func (a vec3) mul(s float64) vec3 { return vec3{a.x * s, a.y * s, a.z * s} }
func (a vec3) dot(b vec3) float64 { return a.x*b.x + a.y*b.y + a.z*b.z }
func (a vec3) cross(b vec3) vec3 {
	return vec3{
		a.y*b.z - a.z*b.y,
		a.z*b.x - a.x*b.z,
		a.x*b.y - a.y*b.x,
	}
}
func (a vec3) normalize() vec3 {
	l := math.Sqrt(a.x*a.x + a.y*a.y + a.z*a.z)
	if l <= 1e-12 {
		return vec3{}
	}
	inv := 1.0 / l
	return vec3{a.x * inv, a.y * inv, a.z * inv}
}

type mat4 [16]float64

func mat4Mul(a, b mat4) mat4 {
	var r mat4
	for row := 0; row < 4; row++ {
		for col := 0; col < 4; col++ {
			var s float64
			for k := 0; k < 4; k++ {
				s += a[row*4+k] * b[k*4+col]
			}
			r[row*4+col] = s
		}
	}
	return r
}

func mat4RotY(angle float64) mat4 {
	c, s := math.Cos(angle), math.Sin(angle)
	return mat4{
		c, 0, s, 0,
		0, 1, 0, 0,
		-s, 0, c, 0,
		0, 0, 0, 1,
	}
}

func mat4RotX(angle float64) mat4 {
	c, s := math.Cos(angle), math.Sin(angle)
	return mat4{
		1, 0, 0, 0,
		0, c, -s, 0,
		0, s, c, 0,
		0, 0, 0, 1,
	}
}

func (m mat4) mulPoint(v vec3) vec3 {
	x := m[0]*v.x + m[1]*v.y + m[2]*v.z + m[3]
	y := m[4]*v.x + m[5]*v.y + m[6]*v.z + m[7]
	z := m[8]*v.x + m[9]*v.y + m[10]*v.z + m[11]
	w := m[12]*v.x + m[13]*v.y + m[14]*v.z + m[15]
	if w != 0 && w != 1 {
		inv := 1.0 / w
		return vec3{x * inv, y * inv, z * inv}
	}
	return vec3{x, y, z}
}

type triangle struct {
	v0, v1, v2 vec3
	n0, n1, n2 vec3
}

func buildTorusMesh(majorSegs, minorSegs int, majorR, minorR float64) []triangle {
	verts := make([]vec3, majorSegs*minorSegs)
	norms := make([]vec3, majorSegs*minorSegs)
	for i := 0; i < majorSegs; i++ {
		u := 2.0 * math.Pi * float64(i) / float64(majorSegs)
		cu, su := math.Cos(u), math.Sin(u)
		for j := 0; j < minorSegs; j++ {
			v := 2.0 * math.Pi * float64(j) / float64(minorSegs)
			cv, sv := math.Cos(v), math.Sin(v)
			r := majorR + minorR*cv
			idx := i*minorSegs + j
			verts[idx] = vec3{r * cu, r * su, minorR * sv}
			norms[idx] = vec3{cv * cu, cv * su, sv}.normalize()
		}
	}
	tris := make([]triangle, 0, majorSegs*minorSegs*2)
	for i := 0; i < majorSegs; i++ {
		ni := (i + 1) % majorSegs
		for j := 0; j < minorSegs; j++ {
			nj := (j + 1) % minorSegs
			a := i*minorSegs + j
			b := ni*minorSegs + j
			c := ni*minorSegs + nj
			d := i*minorSegs + nj
			tris = append(tris, triangle{verts[a], verts[b], verts[c], norms[a], norms[b], norms[c]})
			tris = append(tris, triangle{verts[a], verts[c], verts[d], norms[a], norms[c], norms[d]})
		}
	}
	return tris
}

func clamp01(x float64) float64 {
	if x < 0 {
		return 0
	}
	if x > 1 {
		return 1
	}
	return x
}

func edgeFn(ax, ay, bx, by, cx, cy float64) float64 {
	return (cx-ax)*(by-ay) - (cy-ay)*(bx-ax)
}

func rasterizeFrame(tris []triangle, mvp mat4, width, height int, fb []uint32, zbuf []float64) {
	for i := 0; i < len(zbuf); i++ {
		zbuf[i] = 1e9
		fb[i] = 0
	}
	lightDir := vec3{0.45, 0.72, 0.53}.normalize()
	viewDir := vec3{0, 0, 1}
	halfVec := lightDir.add(viewDir).normalize()
	wf := float64(width)
	hf := float64(height)

	for _, t := range tris {
		p0 := mvp.mulPoint(t.v0)
		p1 := mvp.mulPoint(t.v1)
		p2 := mvp.mulPoint(t.v2)

		// Perspective projection from camera at z = +4.2
		d0 := 4.2 - p0.z
		d1 := 4.2 - p1.z
		d2 := 4.2 - p2.z
		if d0 <= 0.2 || d1 <= 0.2 || d2 <= 0.2 {
			continue
		}
		sx0, sy0 := (p0.x/d0*1.45+0.5)*wf, (0.5-p0.y/d0*1.45)*hf
		sx1, sy1 := (p1.x/d1*1.45+0.5)*wf, (0.5-p1.y/d1*1.45)*hf
		sx2, sy2 := (p2.x/d2*1.45+0.5)*wf, (0.5-p2.y/d2*1.45)*hf

		area := edgeFn(sx0, sy0, sx1, sy1, sx2, sy2)
		if area <= 1e-6 {
			continue
		}
		invArea := 1.0 / area

		minX := int(math.Floor(math.Min(sx0, math.Min(sx1, sx2))))
		maxX := int(math.Ceil(math.Max(sx0, math.Max(sx1, sx2))))
		minY := int(math.Floor(math.Min(sy0, math.Min(sy1, sy2))))
		maxY := int(math.Ceil(math.Max(sy0, math.Max(sy1, sy2))))
		if minX < 0 {
			minX = 0
		}
		if minY < 0 {
			minY = 0
		}
		if maxX >= width {
			maxX = width - 1
		}
		if maxY >= height {
			maxY = height - 1
		}
		if minX > maxX || minY > maxY {
			continue
		}

		rn0 := mvp.mulPoint(t.n0).normalize()
		rn1 := mvp.mulPoint(t.n1).normalize()
		rn2 := mvp.mulPoint(t.n2).normalize()

		for y := minY; y <= maxY; y++ {
			py := float64(y) + 0.5
			rowOff := y * width
			for x := minX; x <= maxX; x++ {
				px := float64(x) + 0.5
				w0 := edgeFn(sx1, sy1, sx2, sy2, px, py)
				if w0 < 0 {
					continue
				}
				w1 := edgeFn(sx2, sy2, sx0, sy0, px, py)
				if w1 < 0 {
					continue
				}
				w2 := edgeFn(sx0, sy0, sx1, sy1, px, py)
				if w2 < 0 {
					continue
				}
				b0 := w0 * invArea
				b1 := w1 * invArea
				b2 := w2 * invArea
				z := b0*d0 + b1*d1 + b2*d2
				pidx := rowOff + x
				if z >= zbuf[pidx] {
					continue
				}
				zbuf[pidx] = z
				nx := b0*rn0.x + b1*rn1.x + b2*rn2.x
				ny := b0*rn0.y + b1*rn1.y + b2*rn2.y
				nz := b0*rn0.z + b1*rn1.z + b2*rn2.z
				nl := math.Sqrt(nx*nx + ny*ny + nz*nz)
				if nl > 1e-12 {
					inv := 1.0 / nl
					nx *= inv
					ny *= inv
					nz *= inv
				}
				diff := clamp01(nx*lightDir.x + ny*lightDir.y + nz*lightDir.z)
				specDot := clamp01(nx*halfVec.x + ny*halfVec.y + nz*halfVec.z)
				spec2 := specDot * specDot
				spec4 := spec2 * spec2
				spec := spec4 * spec4
				r := uint32(clamp01(0.12+0.68*diff+0.35*spec) * 255.0)
				g := uint32(clamp01(0.16+0.55*diff+0.35*spec) * 255.0)
				b := uint32(clamp01(0.24+0.74*diff+0.35*spec) * 255.0)
				fb[pidx] = (r << 16) | (g << 8) | b
			}
		}
	}
}

func main() {
	const width = 320
	const height = 240
	const frames = 8

	mesh := buildTorusMesh(48, 24, 1.05, 0.42)
	fb := make([]uint32, width*height)
	zbuf := make([]float64, width*height)

	var checksum uint64 = 14695981039346656037
	for f := 0; f < frames; f++ {
		ang := float64(f) * 0.37
		mvp := mat4Mul(mat4RotY(ang), mat4RotX(0.62+ang*0.5))
		rasterizeFrame(mesh, mvp, width, height, fb, zbuf)
		var litPixels uint64
		for i := 0; i < len(fb); i++ {
			px := fb[i]
			if px != 0 {
				litPixels++
				checksum ^= uint64(px) + uint64(i&255)
				checksum *= 1099511628211
			}
		}
		checksum ^= litPixels * 2654435761
	}

	fmt.Println(checksum)
}
