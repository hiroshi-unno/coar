/* A structure whose flexible array member holds pointers, in a byte region
   (its block is also read as bytes), in a safety mode: the member gets no
   companion fields (C allows one flexible member), and the shadows of its
   elements are the region's. */
#include <stdlib.h>
struct table { int n; int *slot[]; };
int main(void) {
  int x = 4, y = 5;
  struct table *t = malloc(sizeof(struct table) + 2 * sizeof(int *));
  unsigned char *raw = (unsigned char *)t;
  int r;
  if (!t) return 0;
  t->n = 2;
  t->slot[0] = &x;
  t->slot[1] = &y;
  r = *t->slot[0] + *t->slot[1] - 9 + (raw[0] - 2);
  free(t);
  return r;
}
