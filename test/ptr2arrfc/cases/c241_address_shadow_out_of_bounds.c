/* The address model in a safety mode: an integer stepped past the end of
   the block its address came from keeps that block's shadow, so the access
   through the pointer made from it is an invalid dereference. */
#include <stdlib.h>
struct s { long a; int b; int c; };
int main(void) {
  struct s *p = malloc(sizeof(struct s));
  int r;
  if (!p) return 0;
  p->a = 1; p->b = 2; p->c = 3;
  unsigned long t = (unsigned long)p;
  unsigned long u = t + sizeof(struct s);
  r = *((int *)u);
  free(p);
  return r;
}
