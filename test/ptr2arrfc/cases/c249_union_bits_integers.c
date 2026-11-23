/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Unions of one word of numbers with no floating-point member: integers of
   different widths, an array member subscripted by constants, a structure
   member read and written field by field and whole, bit-fields (signed and
   unsigned), an enumeration and a _Bool, unions of one and two bytes, a
   union inside a structure and in an array, passed and returned by value
   and reached through a pointer; brace initialisers of locals and of
   globals; a float in half of a union of a double's size. Each becomes a
   structure of the union's bits. */
#include <stdio.h>
typedef union { unsigned i[2]; long long j; } pair;
typedef union { int a; char b; signed char sc; unsigned short h[2]; } word;
struct parts { unsigned char a; unsigned short b; };
typedef union { struct parts s; unsigned c; } overlay;
typedef union { struct { unsigned a : 5; unsigned b : 3; int c : 4; } f; unsigned w; } fields;
typedef union { char c; _Bool b; signed char s; } one;
typedef union { short s; unsigned char b[2]; } two;
enum colour { RED, GREEN = 7, BLUE = 300 };
typedef union { enum colour e; unsigned u; } tagged;
typedef union { struct { float lo; float hi; } f; unsigned long long bits; double d; } halves;
struct holder { int tag; word w; };
extern int __VERIFIER_nondet_int(void);
/* one value per printf: the mathematical reading passes wide integers */
static void show(long long v) { printf("%lld\n", v); }
static void showf(double v) { printf("%a\n", v); }

static pair gp = { .i = { 1, 2 } };
static overlay go_ = { .s = { 0x11, 0x2233 } };
static fields gf = { .f = { 3, 5, -2 } };
static struct holder gh = { 9, { .a = 0x01020304 } };
static halves ghv = { .f = { 1.0f, -2.0f } };

static word bump(word w) { w.a += 1; return w; }
static void poke(word *p, int k) { p->h[1] = (unsigned short)k; }

int main(void) {
    int n = __VERIFIER_nondet_int();
    pair p = { .i = { 1, 1 } };
    show((long long)(p.j));
    p.j = -2;
    show((long long)(p.i[0])); show((long long)(p.i[1]));
    p.i[1] = (unsigned)n;
    show((long long)(p.j));
    show((long long)(gp.j)); show((long long)(go_.c & 0xffu)); show((long long)(go_.c >> 16));

    word w;
    w.a = 0x80c1;
    show((long long)(w.b)); show((long long)(w.sc)); show((long long)(w.h[0])); show((long long)(w.h[1]));
    w.sc = -3;
    show((long long)((unsigned)w.a));
    w = bump(w);
    poke(&w, n);
    show((long long)((unsigned)w.a));

    overlay o;
    o.c = 0xa1b2c3d4u;
    show((long long)(o.s.a)); show((long long)(o.s.b));
    o.s.b = 0x1234;
    show((long long)(o.c));
    struct parts whole = o.s;
    whole.a = 7;
    o.c = 0;
    o.s = whole;
    show((long long)(o.s.a)); show((long long)(o.s.b));

    fields f;
    f.w = 0xffffffffu;
    show((long long)(f.f.a)); show((long long)(f.f.b)); show((long long)(f.f.c));
    f.f.b = 2;
    f.f.c = n;
    show((long long)(f.w)); show((long long)(f.f.c));
    show((long long)(gf.f.a)); show((long long)(gf.f.b)); show((long long)(gf.f.c)); show((long long)(gf.w & 0xfffu));

    one x;
    x.c = 1;
    show((long long)(x.b)); show((long long)(x.s));
    x.s = -1;
    show((long long)(x.c));
    two t;
    t.s = -2;
    show((long long)(t.b[0])); show((long long)(t.b[1]));
    t.b[1] = 1;
    show((long long)(t.s));

    tagged g;
    g.e = BLUE;
    show((long long)(g.u));
    g.u = 7;
    show((long long)(g.e == GREEN));

    halves hv;
    hv.d = 2.0;
    showf((double)hv.f.lo); showf((double)hv.f.hi);
    hv.f.lo = 1.5f;
    show((long long)(hv.bits));
    show((long long)(ghv.bits));

    struct holder hs[2] = { { 1, { .a = 5 } }, { 2, { .b = 6 } } };
    hs[0].w.h[1] = 1;
    hs[1].w = hs[0].w;
    show((long long)(hs[0].tag)); show((long long)(hs[1].tag)); show((long long)((unsigned)hs[1].w.a)); show((long long)((unsigned)gh.w.h[1]));
    show((long long)((int)sizeof(hv.f))); show((long long)((int)sizeof(word)));
    return 0;
}
