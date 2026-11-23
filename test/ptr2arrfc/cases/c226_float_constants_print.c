/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Floating-point constants as the front end prints them: decimal and
   hexadecimal literals that are not exact, the largest and smallest values,
   negated literals, integer constants converted to floating point (which
   the front end folds), float literals and long double literals. The
   output must give clang and gcc the same values, printed exactly. */
#include <stdio.h>
static const double huge = 1.0e300, tiny = 1.0e-300;
static const float fsmall = 1.0e-30f, third = 0.333333333f;
int main(void) {
    double a[] = { 0.1, -0.1, 1e300 * 1.0, 6.9314718036912381649e-01, 0x1.fffffffffffffp+1023,
                   4.9406564584124654e-324, 2.2250738585072014e-308, (double)3, (double)-7,
                   (double)(1LL << 53) + 1, 1.0 / 3.0, -0.0, 1.4426950408889634074 };
    for (int i = 0; i < 13; i++) printf("%a\n", a[i]);
    float b[] = { 0.1f, 3.40282347e+38f, 1.17549435e-38f, (float)16777217, -2.5f, 6.9313812256e-01f };
    for (int i = 0; i < 6; i++) printf("%a\n", (double)b[i]);
    printf("%a %a %a %a\n", huge, tiny, (double)fsmall, (double)third);
    long double l = 0.1L;
    printf("%La\n", l);
    return 0;
}
