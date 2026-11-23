extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* frem is C fmod (this input is compiled with -fno-math-errno, which makes the call an frem): -7 fmod 3 = -1 */
double fmod(double, double);
int main(void) { double a = -7.0, b = 3.0; double r = __builtin_fmod(a, b); if (r != -1.0) reach_error(); return 0; }
