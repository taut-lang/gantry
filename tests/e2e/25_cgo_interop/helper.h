#ifndef GANTRY_E2E_HELPER_H
#define GANTRY_E2E_HELPER_H

#define HELPER_MAGIC 100

struct Pair {
    int a;
    int b;
};

int helper_add(int x, int y);
double helper_scale(double v, double factor);
char *helper_greet(const char *name);
int helper_invoke_go(int x, int y);
int helper_sum_pair(struct Pair *p);

#endif
