#include "cabi_helper.h"

struct Pair c_add_pair(struct Pair x, struct Pair y) {
    struct Pair r;
    r.a = x.a + y.a;
    r.b = x.b + y.b;
    return r;
}

struct MixID c_bump_mix(struct MixID m) {
    struct MixID r;
    r.a = m.a + 7;
    r.b = m.b + 3.5;
    return r;
}

struct Vec4 c_add_vec4(struct Vec4 u, struct Vec4 v) {
    struct Vec4 r;
    r.x = u.x + v.x;
    r.y = u.y + v.y;
    r.z = u.z + v.z;
    r.w = u.w + v.w;
    return r;
}

struct Big4 c_transform_big4(struct Big4 b) {
    struct Big4 r;
    r.a = b.a + 100;
    r.b = b.b + 200;
    r.c = b.c + 300;
    r.d = b.d + 400;
    return r;
}

struct Pair c_roundtrip_go_pair(struct Pair p) {
    struct Pair q = go_cb_pair(p);
    q.a += 1;
    q.b += 2;
    return q;
}

struct Vec4 c_roundtrip_go_vec4(struct Vec4 v) {
    struct Vec4 q = go_cb_vec4(v);
    q.x += 1.0f;
    q.w += 2.0f;
    return q;
}

struct Big4 c_roundtrip_go_big4(struct Big4 b) {
    struct Big4 q = go_cb_big4(b);
    q.a += 10;
    q.d += 20;
    return q;
}
