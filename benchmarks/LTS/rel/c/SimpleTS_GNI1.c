// The program of benchmarks/pfwnCSP/cav2021rel/SimpleTS_GNI1_sat.clp, as C for
// -p ltsrel: inputs x and high (globals declared only), result the global
// ret; the paper's * is __VERIFIER_nondet_int().
extern int x;
extern int high;
int ret;
extern int __VERIFIER_nondet_int(void);

static int prog(int x, int high) {
  while (__VERIFIER_nondet_int()) {
    if (__VERIFIER_nondet_int()) x++; else x--;
  }
  return high + x;
}

int main(void) {
  ret = prog(x, high);
  return 0;
}
