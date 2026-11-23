/* The address model: an object's address travels in an integer (a
   callback's data word) and comes back as a pointer to the same object.
   The region stays one of structures; an error number in a pointer is
   above every address, an address is aligned and is not NULL, and the
   addresses of two objects differ. */
#include <stdlib.h>
extern void abort(void);
struct dev { int id; int val; struct dev *next; };
unsigned long cb_data;
struct dev g;
static void callback(unsigned long data) {
  struct dev *d = (struct dev *)data;
  d->val = d->val + 1;
}
int main(void) {
  struct dev *p = malloc(sizeof(struct dev));
  if (!p) return 0;
  p->id = 1; p->val = 41; p->next = &g;
  g.val = 7;
  cb_data = (unsigned long)p;
  callback(cb_data);
  if (p->val != 42) abort();
  unsigned long a = (unsigned long)p;
  if ((a & 3UL) != 0) abort();
  if (a == 0) abort();
  if ((unsigned long)p->next != (unsigned long)&g) abort();
  if ((unsigned long)p == (unsigned long)&g) abort();
  callback((unsigned long)p->next);
  if (g.val != 8) abort();
  struct dev *q = (struct dev *)(long)-12;
  if ((unsigned long)q < (unsigned long)-4095) abort();
  if ((unsigned long)p >= (unsigned long)-4095) abort();
  if (q == p || q == &g) abort();
  struct dev arr[3];
  struct dev *e = &arr[2];
  unsigned long one = (unsigned long)&arr[1] - (unsigned long)&arr[0];
  if ((unsigned long)e - (unsigned long)&arr[0] != one + one) abort();
  if (one < sizeof(int) + sizeof(int) + sizeof(struct dev *)) abort();
  if (!((unsigned long)&arr[0] < (unsigned long)e)) abort();
  if (e - (struct dev *)(unsigned long)&arr[0] != 2) abort();
  return p->val - 42;
}
