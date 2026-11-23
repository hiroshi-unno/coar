/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Floating-point values in byte regions: the bytes of a double read and
   written through an unsigned char pointer, a float read as an unsigned int
   through a cast pointer, and memcpy between a float and an integer. Each
   region is a byte region, whose float and double cells are read and
   written through their IEEE 754 encoding. */
#include <stdio.h>
#include <string.h>
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
int main(void) {
    double d = 1.0;
    unsigned char *p = (unsigned char *)&d;
    if (p[7] != 0x3f || p[6] != 0xf0) return 1;
    p[7] = 0xc0; /* -2.0: 0xc000000000000000 */
    p[6] = 0x00;
    if (d != -2.0) return 2;
    double e = __VERIFIER_nondet_double();
    unsigned char *q = (unsigned char *)&e;
    /* one integer per printf: the z-reading widens integers to 128 bits,
       and a second variadic integer would be read from the first one's
       upper half */
    printf("%02x\n", q[0]);
    printf("%02x\n", q[7]);
    float f = __VERIFIER_nondet_float();
    unsigned *w = (unsigned *)&f;
    printf("%08x\n", *w);
    *w = 0x40490fdbu; /* pi as a float */
    printf("%a\n", (double)f);
    unsigned long long bits;
    double g = __VERIFIER_nondet_double();
    memcpy(&bits, &g, sizeof bits);
    printf("%016llx\n", bits);
    bits ^= 0x8000000000000000ULL;
    memcpy(&g, &bits, sizeof g);
    printf("%a\n", g);
    return 0;
}
