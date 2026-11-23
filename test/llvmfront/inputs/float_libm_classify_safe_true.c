extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
/* glibc classifications: __isnan 1 or 0, __isinf -1 at -infinity, __fpclassify 2 (FP_ZERO) at zero */
extern int __isnan(double); extern int __isinf(double); extern int __fpclassify(double);
int main(void) {
  double x = __VERIFIER_nondet_double();
  if ((x != x) != (__isnan(x) == 1)) reach_error();
  if (x < 0.0 && __isinf(x) && __isinf(x) != -1) reach_error();
  if (x == 0.0 && __fpclassify(x) != 2) reach_error();
  return 0;
}
