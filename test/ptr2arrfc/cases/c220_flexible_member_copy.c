/* p2a-expect: normal=0 */
/* A struct whose last member is a zero-length array, used as a member that
   is not the last one of another struct and never named: the member's type
   becomes a copy without the array, of the same layout, so the fields after
   it keep their offsets.  The struct itself, with its array, is used
   through a pointer elsewhere. */
#include <stdlib.h>
struct buf { struct buf *next; int used; unsigned long data[0U]; };
struct head { struct buf *h; struct buf sentinel; int after; };
struct head hd;
int main(void) {
  struct buf *b = malloc(sizeof(struct buf) + 2 * sizeof(unsigned long));
  b->used = 2;
  b->data[1] = 9;
  hd.h = b;
  hd.after = 3;
  int r = (hd.after == 3 && hd.h->data[1] == 9 && hd.h->used == 2) ? 0 : 1;
  free(b);
  return r;
}
