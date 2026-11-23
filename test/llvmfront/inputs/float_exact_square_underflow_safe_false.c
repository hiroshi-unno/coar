extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* x*x underflows to 0 for x = 1e-30f */
int main(void) { float x = __VERIFIER_nondet_float(); if (x != 0.0f) { float y = x * x; if (y == 0.0f) reach_error(); } return 0; }
