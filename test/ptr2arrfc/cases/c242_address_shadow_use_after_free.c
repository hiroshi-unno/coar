/* The address model in a safety mode: the integer made from a pointer to a
   block that is then released gives a pointer to the released block. */
#include <stdlib.h>
int main(void) {
  int *p = malloc(4 * sizeof(int));
  int r;
  if (!p) return 0;
  p[1] = 7;
  unsigned long t = (unsigned long)p;
  free(p);
  r = *((int *)(t + sizeof(int)));
  return r;
}
