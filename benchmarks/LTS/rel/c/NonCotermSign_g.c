// g of benchmarks/pfwnCSP/cav2021rel/coterm/NonCotermSign_unsat.clp, as C for -p ltsrel: inputs x and y (globals declared only), no result.
extern int x;
extern int y;

static void f(int x, int y) {
  while (x > 0) { x = x - 2 * y; }
}

int main(void) {
  f(x, y);
  return 0;
}
