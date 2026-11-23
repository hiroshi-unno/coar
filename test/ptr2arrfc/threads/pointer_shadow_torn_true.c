/* p2a-mode: memory-safety */
/* A shared pointer is changed from a one-int block to a four-int block while
   another thread dereferences it: either value is valid at its first cell, so
   no violation is reachable, unless the reader can see one block's address
   with the other block's shadow (its first index and length), which a
   pointer and its shadow read or written as separate steps allow. */
#include <pthread.h>
#include <stdlib.h>
int *gp;
int *big;
void *writer(void *arg) { gp = big; return 0; }
void *reader(void *arg) { int *p = gp; *p = 1; return 0; }
int main(void) {
  pthread_t t1, t2;
  int *small = malloc(sizeof(int));
  big = malloc(4 * sizeof(int));
  if (small == 0 || big == 0) return 0;
  gp = small;
  pthread_create(&t1, 0, writer, 0);
  pthread_create(&t2, 0, reader, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
