extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* a double passed to and returned from a function */
double half(double x) { return x / 2.0; }
int main(void) { double s = __VERIFIER_nondet_double(); int n = 0; while (n < 5) { s = half(s); n++; } if (n != 5) reach_error(); return 0; }
