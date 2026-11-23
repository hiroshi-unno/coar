// f of benchmarks/pfwnCSP/cav2021rel/coterm/CotermAngelicNondet_*.clp, as C
// for -p ltsrel: input x (a global declared only), no result; the paper's
// max(*, 1), with * read as any integer.
extern int x;
extern int __VERIFIER_nondet_int(void);

static void f(int x) {
  while (x > 0) {
    int r = __VERIFIER_nondet_int();
    if (r < 1) r = 1;
    x = x - r;
  }
}

int main(void) {
  f(x);
  return 0;
}
