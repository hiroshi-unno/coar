extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
/* no integer square is 2, so (float)(x*x) - 2 is never 0; once answered NO
   through an unsound to_fp of a non-constant integer in the solver */
int main(void) {
  int x = __VERIFIER_nondet_int();
  if (x < -10 || x > 10) return 0;
  float y = x * x - 2.f;
  if (y == 0.f) reach_error();
  return 0;
}
