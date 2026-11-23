/* p2a-expect: normal=0 */
/* Unions through which a pointer's bytes are read at another type: a
   pointer over an integer of its width, read both ways and compared; a
   pointer over an array of characters that is only written; a structure
   with a pointer over a structure of integers. The pointer fields become
   integers under casts, and the program is one with casts between integers
   and pointers. */
#include <stdio.h>
#include <stdlib.h>
struct node { int val; struct node *next; };
union word { void *p; unsigned long l; };
union data { struct node *n; char str[sizeof(void *)]; };
union pair { struct { struct node *n; int k; } a; struct { unsigned long bits; int k; } b; };
extern int __VERIFIER_nondet_int(void);
static void show(long long v) { printf("%lld\n", v); }

static union word gw;

int main(void) {
    int n = __VERIFIER_nondet_int();
    struct node n1 = { 3, 0 }, n2 = { 4, &n1 };
    union word w;
    w.p = &n1;
    /* nothing computed from an address is printed: the checks branch */
    if (w.l == 0) return 1;
    if (w.l != (unsigned long)&n1) return 2;
    show(((struct node *)w.p)->val);
    union word v;
    v.l = w.l;
    if (v.p != w.p) return 3;
    show(((struct node *)v.p)->val);
    gw = w;
    show(((struct node *)gw.p)->val);
    w.l = 0;
    if (w.p != 0) return 4;

    union data d;
    d.str[0] = (char)n;
    d.n = &n2;
    show(d.n->next->val);

    union pair p;
    p.a.n = &n2;
    p.a.k = 5;
    if (p.b.bits == 0) return 5;
    if (p.b.k != 5) return 7;
    p.b.bits = 0;
    if (p.a.n != 0) return 6;
    return 0;
}
