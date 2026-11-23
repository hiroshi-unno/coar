/* The address model in a safety mode: the difference of two addresses is a
   number, and an access through a pointer made from a number is an invalid
   dereference whatever the number. */
#include <stdlib.h>
int main(void) {
  int a[4] = { 1, 2, 3, 4 };
  int *q = malloc(sizeof(int));
  int r = 0;
  if (!q) return 0;
  unsigned long x = (unsigned long)&a[2];
  unsigned long y = (unsigned long)&a[0];
  unsigned long d = x - y;
  if (d == 2 * sizeof(int)) r = *((int *)(d + 4096));
  free(q);
  return r;
}
