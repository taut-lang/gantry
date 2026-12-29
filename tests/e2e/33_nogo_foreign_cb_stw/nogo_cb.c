#include "nogo_cb.h"
#include <pthread.h>
#include <stdlib.h>

typedef struct {
    int64_t tid;
    int64_t iters;
    int64_t sum;
} NoGoForeignArg;

static void *nogo_foreign_worker(void *raw) {
    NoGoForeignArg *arg = (NoGoForeignArg *)raw;
    int64_t acc = 0;
    for (int64_t i = 0; i < arg->iters; i++) {
        acc += go_nogo_gc_cb(arg->tid, i);
    }
    arg->sum = acc;
    return NULL;
}

int64_t nogo_run_foreign_gc_cb(int64_t n_threads, int64_t iters) {
    if (n_threads <= 0 || n_threads > 8) return -1;
    pthread_t th[8];
    NoGoForeignArg args[8];
    for (int64_t i = 0; i < n_threads; i++) {
        args[i].tid = i + 1;
        args[i].iters = iters;
        args[i].sum = 0;
        if (pthread_create(&th[i], NULL, nogo_foreign_worker, &args[i]) != 0) {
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
