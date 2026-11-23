/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* Unions whose scalars all have one type: float arrays of different shapes
   handed to functions as arrays (the buffers of generated numeric code),
   integers against a structure of integers copied, passed and returned
   whole, pointers of different types, a union inside a structure, in an
   array and on the heap, brace initialisers of a local and of a global.
   Each becomes an array of its cells, or a structure of one where the
   union is copied. */
#include <stdio.h>
#include <stdlib.h>
union buf { float a[1][4]; float b[2][3]; float c[1][8]; };
struct xy { int x; int y; };
union vec { int v[2]; struct xy s; };
struct node { int val; };
union ptrs { struct node *n; int *i; void *any[1]; };
struct holder { int tag; union buf b; int after; };
extern int __VERIFIER_nondet_int(void);
static void show(long long v) { printf("%lld\n", v); }
static void showf(double v) { printf("%a\n", v); }

static union buf tu0;
static union buf tu1 = { .b = { { 1.0f, 2.0f, 3.0f }, { 4.0f, 5.0f, 6.0f } } };
static union vec gv = { .s = { 7, 8 } };

static void fill(float x[1][4], float k) {
    for (int i = 0; i < 4; i++) x[0][i] = k + (float)i;
}
static void widen(const float in[1][4], float out[1][8]) {
    for (int i = 0; i < 8; i++) out[0][i] = in[0][i % 4] * 2.0f;
}
static float sum(const float m[2][3]) {
    float s = 0.0f;
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 3; j++) s += m[i][j];
    return s;
}
static union vec swap(union vec a) {
    union vec r;
    r.v[0] = a.s.y;
    r.v[1] = a.s.x;
    return r;
}

int main(void) {
    int n = __VERIFIER_nondet_int();
    fill(tu0.a, 1.0f);
    widen(tu0.a, tu1.c);
    showf(tu1.c[0][7]);
    showf(sum(tu1.b));
    tu0.b[1][2] = 9.0f;
    showf(tu0.c[0][5]);
    float *p = &tu0.b[1][0];
    p[1] = 0.5f;
    showf(tu0.a[0][3]);
    showf(tu0.c[0][4]);

    union vec a = { .v = { 1, 2 } };
    union vec b = swap(a);
    show(b.s.x);
    show(b.s.y);
    struct xy whole = b.s;
    whole.x += n % 3;
    a.s = whole;
    show(a.v[0] - n % 3);
    show(gv.v[0] + gv.v[1]);
    b = a;
    show(b.v[1]);

    struct node nd = { 5 };
    int cell = 6;
    union ptrs q;
    q.n = &nd;
    show(q.n->val);
    q.i = &cell;
    show(*q.i);
    show(q.any[0] == (void *)&cell);

    struct holder hs[2];
    hs[1].tag = 3;
    hs[1].after = 4;
    for (int i = 0; i < 8; i++) hs[1].b.c[0][i] = (float)(i * i);
    hs[0] = hs[1];
    showf(hs[0].b.b[1][1]);
    show(hs[0].tag + hs[0].after);

    union buf *h = malloc(sizeof(union buf));
    if (!h) return 0;
    fill(h->a, 3.0f);
    h->c[0][7] = 1.0f;
    showf(h->b[0][2] + h->b[1][1] * 0.0f + h->c[0][7]);
    show((long long)sizeof(h->b));
    free(h);
    return 0;
}
