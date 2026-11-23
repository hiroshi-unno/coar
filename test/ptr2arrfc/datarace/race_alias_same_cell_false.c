/* Two pointers to one heap cell, each written by its own thread. */
#include <pthread.h>
#include <stdlib.h>
int *p, *q;
void *t0(void *x) { *p = 1; return 0; }
void *t1(void *x) { *q = 2; return 0; }
int main(void) {
  pthread_t h0, h1;
  p = malloc(sizeof(int));
  if (!p) return 0;
  q = p;
  pthread_create(&h0, 0, t0, 0);
  pthread_create(&h1, 0, t1, 0);
  pthread_join(h0, 0);
  pthread_join(h1, 0);
  return 0;
}
