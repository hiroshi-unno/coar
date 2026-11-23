/* The address model in a safety mode: a block whose address is kept in an
   integer and in a pointer made from it is never released. */
#include <stdlib.h>
int *keep;
int main(void) {
  int *p = malloc(2 * sizeof(int));
  if (!p) return 0;
  unsigned long t = (unsigned long)p;
  keep = (int *)(t + sizeof(int));
  keep[0] = 1;
  return keep[0] - 1;
}
