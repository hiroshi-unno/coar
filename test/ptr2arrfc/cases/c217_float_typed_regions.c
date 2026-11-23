/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Floating-point objects in typed regions: the address of a double taken,
   a pointer to a float passed to a function, a structure with a double
   field reached through a pointer, an array of doubles walked by a pointer,
   a block of doubles from malloc cleared by memset with 0, one from calloc,
   and a global initialised with a floating-point value. Each region holds
   one cell type, so the cells keep the floating-point type. */
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
struct P { int tag; double x; double y; };
double g = 2.5;
static void bump(float *f) { *f = *f + 1.0f; }
static double sum(const double *a, int n) {
    double s = 0.0;
    for (const double *p = a; p < a + n; p++) s += *p;
    return s;
}
int main(void) {
    double d = __VERIFIER_nondet_double();
    double *pd = &d;
    *pd = *pd * 2.0;
    float f = __VERIFIER_nondet_float();
    bump(&f);
    struct P pt = { 1, __VERIFIER_nondet_double(), 0.5 };
    struct P *pp = &pt;
    pp->y = pp->x - pp->y;
    double arr[4] = { 0.25, d, -1.0, 3.0 };
    double *q = malloc(3 * sizeof(double));
    if (!q) return 0;
    memset(q, 0, 3 * sizeof(double));
    q[1] = sum(arr, 4);
    double *z = calloc(2, sizeof(double));
    if (!z) { free(q); return 0; }
    double *pg = &g;
    *pg += z[0] + z[1];
    printf("%a %a %a %a %a %a %a\n", d, (double)f, pt.x, pt.y, q[0], q[1], g);
    free(q);
    free(z);
    return 0;
}
