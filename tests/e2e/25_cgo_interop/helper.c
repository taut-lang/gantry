#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "helper.h"
#include "_cgo_export.h"

int helper_add(int x, int y) {
    return x + y + HELPER_MAGIC;
}

double helper_scale(double v, double factor) {
    return v * factor;
}

char *helper_greet(const char *name) {
    size_t n = strlen(name) + 8;
    char *buf = (char *)malloc(n);
    if (!buf) {
        return NULL;
    }
    snprintf(buf, n, "hi,%s!", name);
    return buf;
}

int helper_invoke_go(int x, int y) {
    return go_add_cb(x, y) * 2;
}

int helper_sum_pair(struct Pair *p) {
    if (!p) {
        return 0;
    }
    return p->a + p->b;
}
