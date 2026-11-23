// doubleSquare of Shemer et al. (CAV 2019), the program of
// benchmarks/pfwnCSP/cav2021rel/DoubleSquareNI_*.clp, as C for -p ltsrel:
// the inputs h and x are globals declared only (an arbitrary initial value,
// which the specification's pre reads), the result is the global y.
extern int h;
extern int x;
int y;

static int doubleSquare(int h, int x) {
  int z, y = 0;
  if (h) { z = 2 * x; } else { z = x; }
  while (z > 0) { z--; y = y + x; }
  if (!h) { y = 2 * y; }
  return y;
}

int main(void) {
  y = doubleSquare(h, x);
  return 0;
}
