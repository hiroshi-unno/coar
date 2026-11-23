extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
/* glibc __isinf is -1 at -infinity, so == 1 fails there */
extern int __isinf(double);
int main(void) {
  double x = __VERIFIER_nondet_double();
  if (__isinf(x) && __isinf(x) != 1) reach_error();
  return 0;
}
