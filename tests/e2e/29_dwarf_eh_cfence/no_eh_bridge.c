#include "no_eh_bridge.h"
#include "_cgo_export.h"

/* Compiled with -fno-asynchronous-unwind-tables -fno-unwind-tables on Unix:
 * this C frame intentionally carries NO .eh_frame / DWARF unwind info!
 * A Go panic raised inside go_eh_cb MUST be intercepted by Gantry's cold
 * __cfence wrapper before libunwind ever tries to unwind through this frame.
 */
int no_eh_call_go_cb(int mode, int arg) {
    volatile int guard = arg + 17;
    int res = go_eh_cb(mode, arg);
    return res + (guard - arg - 17);
}

int no_eh_nested_call(int depth, int trigger_panic) {
    volatile int tag = depth * 31;
    int res = go_nested_cb(depth, trigger_panic);
    return res + (tag - depth * 31);
}
