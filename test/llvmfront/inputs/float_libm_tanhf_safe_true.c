extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern double __VERIFIER_nondet_double(void);
extern float __VERIFIER_nondet_float(void);
/* tanhf lies in [-1, 1] at any argument but NaN */
extern float tanhf(float);
int main(void) {
  float x = __VERIFIER_nondet_float();
  if (x != x) return 0;
  float y = tanhf(x);
  if (!(y >= -1.0f && y <= 1.0f)) reach_error();
  return 0;
}
