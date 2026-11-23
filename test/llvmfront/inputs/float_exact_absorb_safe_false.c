extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* the same in double: 1e8 + 1 is exact, so the difference is 1 */
int main(void) { double x = 1e8; double y = x + 1.0; double r = y - x; if (r != 0.0) reach_error(); return 0; }
