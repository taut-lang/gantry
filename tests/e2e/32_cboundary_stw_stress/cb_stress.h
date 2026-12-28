#ifndef CB_STRESS_H
#define CB_STRESS_H

#include <stdint.h>

extern int64_t go_alloc_cb(int64_t depth, int64_t seed);
extern int64_t go_foreign_alloc_cb(int64_t tid, int64_t iter);

int64_t cb_stress_nested(int64_t depth, int64_t seed);
int64_t cb_stress_run_foreign_pthreads(int64_t n_threads, int64_t iters);
int32_t cb_stress_call_arith(int32_t (*fn)(int32_t, int32_t), int32_t a, int32_t b);
int32_t cb_stress_call_cmp(int32_t (*fn)(const void *, const void *), const void *a, const void *b);
int64_t cb_stress_invoke_nonleaf_direct(int64_t (*fn)(int64_t), int64_t x);

#endif
