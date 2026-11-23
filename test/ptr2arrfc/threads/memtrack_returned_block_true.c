/* p2a-mode: memtrack
   a thread stores a block a callee allocated and returned: between the
   callee's return and the caller's write, the block is held only by the
   returned value, which is no leak. */
#include <pthread.h>
#include <stdlib.h>

int *g;

int *make(void) {
  int *p = malloc(sizeof(int));
  return p;
}

void *worker(void *arg) {
  g = make();
  return 0;
}

int main(void) {
  pthread_t t;
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, 0);
  return 0;
}
