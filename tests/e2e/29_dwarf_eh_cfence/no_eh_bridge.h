#ifndef NO_EH_BRIDGE_H
#define NO_EH_BRIDGE_H

int no_eh_call_go_cb(int mode, int arg);
int no_eh_nested_call(int depth, int trigger_panic);

#endif
