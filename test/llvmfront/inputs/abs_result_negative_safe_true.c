extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__ ((__nothrow__ , __leaf__)) __attribute__ ((__noreturn__));
void reach_error() { __assert_fail("0", "abs.c", 3, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern long __VERIFIER_nondet_long(void);
extern int abs(int);
extern long imaxabs(long);
/* abs(INT_MIN) is undefined (C11 7.22.6.1p2): under the path-stops reading no execution reaches the error */
int main(void) { int x = __VERIFIER_nondet_int(); int y = abs(x); if (y < 0) reach_error(); return 0; }
