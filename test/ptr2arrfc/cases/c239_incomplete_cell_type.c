/* A block received only by pointers to a type the program declares and
   does not define: its region has no cell type an array could have, and
   is a byte region. */
#include <stdlib.h>
struct opaque;
static struct opaque *keep;
int main(void) {
  struct opaque *p = malloc(8);
  if (!p) return 0;
  keep = p;
  int r = keep != p;
  free(keep);
  return r;
}
