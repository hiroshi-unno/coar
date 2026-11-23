// The program of benchmarks/pfwnCSP/cav2021rel/TS_GNI_*.clp, as C for
// -p ltsrel: inputs high and low (globals declared only), result the global
// x; the paper's * is __VERIFIER_nondet_int().
extern int high;
extern int low;
int x;
extern int __VERIFIER_nondet_int(void);

static int prog(int high, int low) {
  int x;
  if (high) {
    x = __VERIFIER_nondet_int();
    if (x >= low) { return x; } else { while (1) { } }
  } else {
    x = low;
    while (__VERIFIER_nondet_int()) { x++; }
    return x;
  }
}

int main(void) {
  x = prog(high, low);
  return 0;
}
