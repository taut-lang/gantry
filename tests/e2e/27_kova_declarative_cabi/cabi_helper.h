#ifndef GANTRY_E2E_CABI_H
#define GANTRY_E2E_CABI_H

#include <stdint.h>

// 1. Small 8B struct (1 GPR on AAPCS64/SysV/Win64)
struct Pair {
    int32_t a;
    int32_t b;
};

// 2. 16B mixed int+double struct (2 GPR on AAPCS64, GPR+XMM on SysV, indirect+sret on Win64)
struct MixID {
    int64_t a;
    double b;
};

// 3. 16B HFA 4xf32 struct (s0..s3 on AAPCS64, xmm0..xmm1 on SysV, indirect+sret on Win64)
struct Vec4 {
    float x;
    float y;
    float z;
    float w;
};

// 4. 32B >16B large struct (x8 sret + indirect on AAPCS64, sret+byval on SysV/Win64)
struct Big4 {
    int64_t a;
    int64_t b;
    int64_t c;
    int64_t d;
};

struct Pair c_add_pair(struct Pair x, struct Pair y);
struct MixID c_bump_mix(struct MixID m);
struct Vec4 c_add_vec4(struct Vec4 u, struct Vec4 v);
struct Big4 c_transform_big4(struct Big4 b);

// C-to-Go bidirectional struct callbacks (Go implementations via //go:linkname ... C.*)
extern struct Pair go_cb_pair(struct Pair p);
extern struct Vec4 go_cb_vec4(struct Vec4 v);
extern struct Big4 go_cb_big4(struct Big4 b);

struct Pair c_roundtrip_go_pair(struct Pair p);
struct Vec4 c_roundtrip_go_vec4(struct Vec4 v);
struct Big4 c_roundtrip_go_big4(struct Big4 b);

#endif
