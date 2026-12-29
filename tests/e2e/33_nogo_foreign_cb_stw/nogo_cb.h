#ifndef NOGO_CB_H
#define NOGO_CB_H

#include <stdint.h>

extern int64_t go_nogo_gc_cb(int64_t tid, int64_t iter);

int64_t nogo_run_foreign_gc_cb(int64_t n_threads, int64_t iters);

#endif
