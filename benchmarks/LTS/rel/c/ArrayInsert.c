// The program of benchmarks/pfwnCSP/cav2021rel/ArrayInsert_sat.clp, with the
// array operations left out as there, as C for -p ltsrel: inputs len and h
// (globals declared only), result the global i.
extern int len;
extern int h;
int i;

static int arrayInsert(int len, int h) {
  int i = 0;
  while (i < len && i != h) i++;
  len = len + 1;
  while (i < len) i++;
  return i;
}

int main(void) {
  i = arrayInsert(len, h);
  return 0;
}
