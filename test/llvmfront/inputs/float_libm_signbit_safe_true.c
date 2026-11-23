extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
/* __signbit is nonzero below zero; the int it returns is one of the type */
extern int __signbit(double);
int main(void) {
  double x = __VERIFIER_nondet_double();
  if (x < 0.0 && __signbit(x) == 0) reach_error();
  return 0;
}
