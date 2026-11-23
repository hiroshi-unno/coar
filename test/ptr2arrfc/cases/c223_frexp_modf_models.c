/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* The models of frexp, frexpf, modf and modff (pointer-taking libm
   functions): zeros of both signs, a subnormal, normal values of both
   signs, the infinities, a NaN, and nondeterministic values, whose results
   are printed exactly. */
#include <stdio.h>
/* the C library's prototypes (glibc's math.h declares _Float128 functions,
   which the front end does not read) */
extern double frexp(double, int *);
extern float frexpf(float, int *);
extern double modf(double, double *);
extern float modff(float, float *);
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
static void show_d(double x) {
    int e = 7;
    double m = frexp(x, &e);
    double ip = 9.0;
    double fr = modf(x, &ip);
    printf("%a: frexp %a %d modf %a %a\n", x, m, e, fr, ip);
}
static void show_f(float x) {
    int e = 7;
    float m = frexpf(x, &e);
    float ip = 9.0f;
    float fr = modff(x, &ip);
    printf("%a: frexpf %a %d modff %a %a\n", (double)x, (double)m, e, (double)fr, (double)ip);
}
int main(void) {
    double ds[] = { 0.0, -0.0, 4.9406564584124654e-324, 2.2250738585072014e-308, 1.0, -3.0,
                    -3.75, 1e300, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0 };
    for (int i = 0; i < 11; i++) show_d(ds[i]);
    float fs[] = { 0.0f, -0.0f, 1.40129846e-45f, 1.0f, -2.5f, 3.0e38f, 1.0f / 0.0f, 0.0f / 0.0f };
    for (int i = 0; i < 8; i++) show_f(fs[i]);
    for (int i = 0; i < 4; i++) {
        show_d(__VERIFIER_nondet_double());
        show_f(__VERIFIER_nondet_float());
    }
    return 0;
}
