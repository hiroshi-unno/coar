extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* fabs, floor, trunc and the bit-exact sum of 0.1 + 0.2 */
int main(void) { double x = -2.5; double s = 0.1 + 0.2; if (__builtin_fabs(x) != 2.5 || __builtin_floor(x) != -3.0 || __builtin_trunc(x) != -2.0 || s == 0.3) reach_error(); return 0; }
