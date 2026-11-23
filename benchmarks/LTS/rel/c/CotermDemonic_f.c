// f of benchmarks/pfwnCSP/cav2021rel/coterm/NonCotermDemonicNondet_unsat.clp,
// as C for -p ltsrel: input x (a global declared only), no result; the
// paper's * is __VERIFIER_nondet_int(), read as any integer.
extern int x;
extern int __VERIFIER_nondet_int(void);

static void f(int x) {
  while (x > 0) { x = x - __VERIFIER_nondet_int(); }
}

int main(void) {
  f(x);
  return 0;
}
