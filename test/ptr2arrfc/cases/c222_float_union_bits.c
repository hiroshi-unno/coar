/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Unions that reinterpret floating-point values as integers, as newlib's
   libm does: a float and its 32-bit word, a double and its two 32-bit
   halves written one at a time, a double and a signed 64-bit integer, a
   double and a 32-bit integer at its low end; a union reached through a
   pointer, held in an array of structures, copied whole and returned. Each
   becomes a structure of the union's bits. */
#include <stdio.h>
typedef unsigned int u32;
typedef union { float value; u32 word; } fshape;
typedef union { double value; struct { u32 lsw; u32 msw; } parts; } dshape;
typedef union { double value; long long i; } dint;
typedef union { double value; u32 low; } dlow;
struct holder { int tag; dshape u; };
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);

static float fabs_float(float x) {
    fshape u;
    u.value = x;
    u.word &= 0x7fffffffu;
    return u.value;
}

static double set_high(double x, u32 hi) {
    dshape u;
    u.value = x;
    u.parts.msw = hi;
    return u.value;
}

static double from_words(u32 hi, u32 lo) {
    dshape u;
    u.parts.msw = hi;
    u.parts.lsw = lo;
    return u.value;
}

static void negate(dshape *p) { p->parts.msw ^= 0x80000000u; }

static dshape copy(dshape u) { dshape v = u; return v; }

int main(void) {
    float f = __VERIFIER_nondet_float();
    printf("%a\n", (double)fabs_float(f));
    double x = __VERIFIER_nondet_double();
    dshape s;
    s.value = x;
    printf("%08x %08x\n", s.parts.msw, s.parts.lsw);
    printf("%a\n", set_high(x, 0x40000000u));
    printf("%a\n", from_words(0x3ff00000u, 1u));
    negate(&s);
    printf("%a\n", copy(s).value);
    struct holder hs[2];
    hs[1].u.value = 0.5;
    hs[0] = hs[1];
    printf("%08x\n", hs[0].u.parts.msw);
    dint di;
    di.value = -1.5;
    printf("%lld\n", di.i);
    di.i = -4616189618054758400LL; /* the bits of -1.0 */
    printf("%a\n", di.value);
    dlow dl;
    dl.value = 1.0;
    dl.low = 3u;
    printf("%a %08x\n", dl.value, dl.low);
    return 0;
}
