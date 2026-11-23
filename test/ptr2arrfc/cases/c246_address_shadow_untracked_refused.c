/* The address model in a safety mode: an address that reaches a cast
   through a parameter has no shadow to give, and the program is refused in
   a safety mode (it passes without one). */
#include <stdlib.h>
static int read_at(unsigned long a) { return *(int *)a; }
int main(void) {
  int *p = malloc(sizeof(int));
  int r;
  if (!p) return 0;
  *p = 0;
  r = read_at((unsigned long)p);
  free(p);
  return r;
}
