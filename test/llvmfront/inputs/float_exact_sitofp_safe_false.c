extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* 2^24 + 1 is not a float: (float)16777217 == 16777216 */
int main(void) { int n = 16777217; float f = (float)n; if ((int)f != n) reach_error(); return 0; }
