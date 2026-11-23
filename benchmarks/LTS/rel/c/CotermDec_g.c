// g of benchmarks/pfwnCSP/cav2021rel/coterm/*.clp, as C for -p ltsrel:
// input x (a global declared only), no result.
extern int x;

static void g(int x) {
  while (x > 0) { x = x - 1; }
}

int main(void) {
  g(x);
  return 0;
}
