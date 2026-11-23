// squaresSum of Shemer et al. (CAV 2019), the program of
// benchmarks/pfwnCSP/cav2021rel/SquareSum_sat.clp, as C for -p ltsrel: inputs a
// and b (globals declared only), result the global c.  The paper's
// assume(0 < a < b) is __VERIFIER_assume, under which a run violating it
// loops forever and so never reaches a final state.
extern int a;
extern int b;
int c;
extern void __VERIFIER_assume(int);

static int squaresSum(int a, int b) {
  __VERIFIER_assume(0 < a && a < b);
  int c = 0;
  while (a < b) { c += a * a; a++; }
  return c;
}

int main(void) {
  c = squaresSum(a, b);
  return 0;
}
