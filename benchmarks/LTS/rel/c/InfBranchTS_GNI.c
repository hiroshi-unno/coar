// The program of benchmarks/pfwnCSP/cav2021rel/InfBranchTS_GNI_sat.clp, as C for
// -p ltsrel: inputs high and x (globals declared only), no result; the
// paper's max(*, 1), with * read as any integer.
extern int high;
extern int x;
extern int __VERIFIER_nondet_int(void);

static void prog(int high, int x) {
  if (high) {
    while (x > 0) {
      int r = __VERIFIER_nondet_int();
      if (r < 1) r = 1;
      x = x - r;
    }
  } else {
    while (x > 0) { x = x - 1; }
  }
}

int main(void) {
  prog(high, x);
  return 0;
}
