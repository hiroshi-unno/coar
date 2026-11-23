/* p2a-expect: normal=0 memory-safety=0 memory-safety+reach-error=0 memory-cleanup=0 assume-safety=0 */
/* The integers are followed through arithmetic: a number read back from a
   pointer, added to and packed again is still a number, while the object
   the program does point to stays in a region of its own. */
static int cell[4];
static void *next(void *p) { return (void *)((int)(long)p + 1); }
int main(void) {
  int *q = &cell[1];
  void *p = (void *)2;
  p = next(next(p));
  *q = (int)(long)p;
  if (cell[1] != 4) return 1;
  if (p != (void *)4) return 2;
  return 0;
}
