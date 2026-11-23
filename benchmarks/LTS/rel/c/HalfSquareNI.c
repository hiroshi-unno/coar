// halfSquare with each loop body's y += y read as y += i, the program of
// benchmarks/pfwnCSP/cav2021rel/HalfSquareNI_sat.clp, as C for -p ltsrel:
// inputs h and low (globals declared only), result the global y.  The
// paper's assume(low > h > 0) is __VERIFIER_assume, under which a run
// violating it loops forever and so never reaches a final state.
extern int h;
extern int low;
int y;
extern void __VERIFIER_assume(int);

static int halfSquare(int h, int low) {
  __VERIFIER_assume(low > h && h > 0);
  int i = 0, y = 0, v = 0;
  while (h > i) { i++; y += i; }
  v = 1;
  while (low > i) { i++; y += i; }
  return y;
}

int main(void) {
  y = halfSquare(h, low);
  return 0;
}
