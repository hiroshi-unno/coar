extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* floats copied through SSA values, an array and arithmetic the property does not read */
float a[2];
int main(void) { float f = __VERIFIER_nondet_float(); double d = 0.5; a[0] = f; int i = 0;
  while (i < 10) { f = f * 2.0f; d = d + f; a[1] = a[0]; i++; }
  if (i != 10) reach_error(); return 0; }
