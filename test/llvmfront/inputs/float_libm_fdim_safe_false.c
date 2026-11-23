extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
/* fdim(x, 3) is +0 for x <= 3 */
extern double fdim(double, double);
int main(void) {
  double x = __VERIFIER_nondet_double();
  if (!(x >= 1.0 && x <= 8.0)) return 0;
  if (fdim(x, 3.0) == 0.0) reach_error();
  return 0;
}
