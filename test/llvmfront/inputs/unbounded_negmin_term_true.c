/* -m for m = INT_MIN: read as signed, 2^31 is not negative in the unbounded
   reading, so the recursion ends: YES; the mathematical reading takes the
   overflowing sub nsw as undefined and stops that execution: YES too */
extern int __VERIFIER_nondet_int(void);
int f(int m) {
  if (m < 0) return f(-m);
  if (m == 0) return 0;
  return f(m - 1);
}
int main(void) { return f(__VERIFIER_nondet_int()); }
