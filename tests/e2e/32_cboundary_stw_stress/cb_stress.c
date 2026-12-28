#include "cb_stress.h"
#include <pthread.h>
#include <stdlib.h>

int64_t cb_stress_nested(int64_t depth, int64_t seed) {
    return go_alloc_cb(depth, seed) + 1;
}

typedef struct {
    int64_t tid;
    int64_t iters;
    int64_t sum;
} ForeignArg;

static void *foreign_worker(void *raw) {
    ForeignArg *arg = (ForeignArg *)raw;
    int64_t acc = 0;
    for (int64_t i = 0; i < arg->iters; i++) {
        acc += go_foreign_alloc_cb(arg->tid, i);
    }
    arg->sum = acc;
    return NULL;
}

int64_t cb_stress_run_foreign_pthreads(int64_t n_threads, int64_t iters) {
    if (n_threads <= 0 || n_threads > 8) return -1;
    pthread_t th[8];
    ForeignArg args[8];
    for (int64_t i = 0; i < n_threads; i++) {
        args[i].tid = i + 1;
        args[i].iters = iters;
        args[i].sum = 0;
        if (pthread_create(&th[i], NULL, foreign_worker, &args[i]) != 0) {
            return -2;
        }
    }
    int64_t total = 0;
    for (int64_t i = 0; i < n_threads; i++) {
        pthread_join(th[i], NULL);
        total += args[i].sum;
    }
    return total;
}

int32_t cb_stress_call_arith(int32_t (*fn)(int32_t, int32_t), int32_t a, int32_t b) {
    return fn(a, b);
}

int32_t cb_stress_call_cmp(int32_t (*fn)(const void *, const void *), const void *a, const void *b) {
    return fn(a, b);
}

int64_t cb_stress_invoke_nonleaf_direct(int64_t (*fn)(int64_t), int64_t x) {
    return fn(x);
}
