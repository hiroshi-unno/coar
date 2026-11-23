/* The address model in a safety mode: a pointer made from an integer has
   the shadow of the pointer the integer was made from, followed through
   integer variables and arithmetic.  Every access here is inside its
   block, and the blocks are released. */
#include <stdlib.h>
#include <stddef.h>
extern void abort(void);
struct s { long a; int b; int c; char d[8]; };
int main(void) {
  struct s *p = malloc(sizeof(struct s));
  if (!p) return 0;
  p->a = 5; p->b = 6; p->c = 7; p->d[3] = 9;
  unsigned long t = (unsigned long)p;
  unsigned long u = t + offsetof(struct s, b);
  int *ib = (int *)u;
  if (*ib != 6) abort();
  *((int *)(t + offsetof(struct s, c))) = 70;
  if (p->c != 70) abort();
  unsigned long w;
  w = u;
  w = w - offsetof(struct s, b);
  struct s *back = (struct s *)w;
  if (back != p || back->a != 5) abort();
  int x = 3;
  long ax = (long)&x;
  *(int *)ax = 4;
  if (x != 4) abort();
  free((void *)(t & ~7UL));
  return 0;
}
