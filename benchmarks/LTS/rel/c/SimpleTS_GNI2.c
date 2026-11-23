// The program of benchmarks/pfwnCSP/cav2021rel/SimpleTS_GNI2_sat.clp, as C for
// -p ltsrel: input high (a global declared only), result the global x; the
// paper's * is __VERIFIER_nondet_int().
extern int high;
int x;
extern int __VERIFIER_nondet_int(void);

static int prog(int high) {
  int x = high;
  while (__VERIFIER_nondet_int()) {
    if (__VERIFIER_nondet_int()) x++; else x--;
  }
  return x;
}

int main(void) {
  x = prog(high);
  return 0;
}
