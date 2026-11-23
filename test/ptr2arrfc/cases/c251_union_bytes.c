/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Unions kept in bytes: members of different types too large for one word,
   an array member subscripted by a variable, the address of a member taken,
   a pointer member that overlaps only pointers, a union inside a structure,
   in an array and on the heap, a nested union; a union and a structure
   holding one assigned, passed and returned by value; brace initialisers
   of a local and of a global, one leaving array elements out. The objects that hold one live in byte
   regions. */
#include <stdio.h>
#include <stdlib.h>
struct node { int val; struct node *next; };
union big { unsigned w[4]; unsigned char b[16]; struct { unsigned long long lo, hi; } q; };
union mix { int a; short h[2]; unsigned char c[4]; };
union link { struct node *n; struct { struct node *first; int extra; } s; };
union outer { union mix m; unsigned u; struct { unsigned char x; union mix in; } t; };
struct holder { int tag; union big g; int after; };
extern int __VERIFIER_nondet_int(void);
static void show(long long v) { printf("%lld\n", v); }

static union big gb = { .w = { 1, 2, 3, 4 } };
static struct holder gh = { 7, { .b = { 9, 8, 7 } }, 6 };

static unsigned sum_bytes(union big g) {
    unsigned s = 0;
    for (int i = 0; i < 16; i++) s += g.b[i];
    return s;
}
static union big twice(union big g) {
    for (int i = 0; i < 4; i++) g.w[i] *= 2;
    return g;
}
static struct holder wrap(union big g, int tag) {
    struct holder h;
    h.tag = tag;
    h.g = g;
    h.after = tag + 1;
    return h;
}
static void set(int *p, int v) { *p = v; }

int main(void) {
    int n = __VERIFIER_nondet_int();
    int k = (n % 4 + 4) % 4;
    union big g = { .q = { 0x0102030405060708ULL, 0x1112131415161718ULL } };
    show(g.w[k]);
    show(g.b[k + 8]);
    g.b[k] = 0xff;
    show(g.q.lo != 0x0102030405060708ULL);
    show(sum_bytes(gb));
    union big d = twice(gb);
    show(d.w[3]);
    show(gb.w[3]);
    show(gh.g.w[0]);
    show(gh.tag + gh.after);
    struct holder h = wrap(d, 3);
    show(h.g.b[4]);
    show(h.after);
    struct holder hs[2];
    hs[1] = h;
    hs[0] = hs[1];
    hs[0].g.w[k] = 5;
    show(hs[0].g.w[k] + hs[1].g.w[1]);

    /* elements and members the initialiser leaves out are zero */
    struct holder hz[3] = { { 1, { .w = { 5 } }, 2 } };
    show(hz[0].g.w[0] + hz[0].g.w[1] + hz[2].after + hz[1].g.b[15]);
    union mix m;
    set(&m.a, 0x01020304);
    show(m.h[1]);
    unsigned char *cp = m.c;
    cp[k] = 0;
    show(m.a != 0x01020304);
    short *hp = &m.h[0];
    hp[1] = -1;
    show(m.c[3]);

    struct node n1 = { 1, 0 }, n2 = { 2, &n1 };
    union link l;
    l.n = &n2;
    show(l.s.first->next->val);
    l.s.extra = 4;
    l.s.first = &n1;
    show(l.n->val + l.s.extra);

    union outer o;
    o.u = 0x0a0b0c0d;
    show(o.m.c[1]);
    o.t.in.h[0] = 0x1111;
    show(o.t.x);
    show(o.t.in.c[1]);

    union big *hp2 = malloc(2 * sizeof(union big));
    if (!hp2) return 0;
    hp2[1] = g;
    hp2[0] = hp2[1];
    show(hp2[0].b[9]);
    hp2[1].q.hi = 3;
    show(hp2[1].w[2] + hp2[0].w[3]);
    free(hp2);
    return 0;
}
