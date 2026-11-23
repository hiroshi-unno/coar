/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Uninitialised long doubles, a scalar and an array, written before they
   are read: with --uninit=nondet each starts with
   __p2a_nondet_long_double() (zero in the differential run). */
#include <stdio.h>
extern int __VERIFIER_nondet_int(void);
int main(void) {
    long double x;
    long double a[3];
    int n = __VERIFIER_nondet_int();
    if (n > 0) x = 2.5L; else x = -1.0L;
    for (int i = 0; i < 3; i++) a[i] = x * i;
    printf("%Lg %Lg\n", x, a[2]);
    return 0;
}
