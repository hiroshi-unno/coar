/* The address model: numbers wider than an int kept in pointers (they do
   not fit the index of the first form), compared with each other, with
   NULL and with an object's address, and ordered as addresses are. */
extern void abort(void);
struct box { void *p; };
int main(void) {
  int x = 1;
  struct box b;
  b.p = (void *)0x123456789UL;
  if ((unsigned long)b.p != 0x123456789UL) abort();
  void *minus = (void *)-1L;
  if ((long)minus != -1) abort();
  if (!(b.p < minus)) abort();           /* -1 is the highest address */
  void *one = (void *)1;
  if (!(one < b.p)) abort();
  if (one == (void *)0 || minus == (void *)0) abort();
  void *px = &x;
  if (px == one || px == minus) abort();
  if (!((unsigned long)px > 0xffffUL)) abort();
  if (!((unsigned long)px < (unsigned long)minus)) abort();
  b.p = px;
  if (*(int *)b.p != 1) abort();
  unsigned int narrow = 0x80000000U;
  void *q = (void *)(unsigned long)narrow;
  if ((unsigned long)q != 0x80000000UL) abort();
  return 0;
}
