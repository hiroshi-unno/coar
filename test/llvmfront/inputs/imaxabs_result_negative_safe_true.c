extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__ ((__nothrow__ , __leaf__)) __attribute__ ((__noreturn__));
void reach_error() { __assert_fail("0", "abs.c", 3, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern long __VERIFIER_nondet_long(void);
extern int abs(int);
extern long imaxabs(long);
/* imaxabs(LONG_MIN) is undefined (C11 7.8.2.1p2) */
int main(void) { long x = __VERIFIER_nondet_long(); long y = imaxabs(x); if (y < 0) reach_error(); return 0; }
