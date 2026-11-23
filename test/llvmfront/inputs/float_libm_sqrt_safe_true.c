extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
/* libm sqrtf is IEEE 754 square root, correctly rounded: sqrtf(x) <= 3 for x in [0, 9] */
extern float sqrtf(float);
int main(void) {
  float x = __VERIFIER_nondet_float();
  if (!(x >= 0.0f && x <= 9.0f)) return 0;
  if (!(sqrtf(x) <= 3.0f)) reach_error();
  return 0;
}
