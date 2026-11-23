/* p2a-mode: memtrack
   main allocates a block into a global, a thread releases it: nothing is
   lost. */
#include <pthread.h>
#include <stdlib.h>

int *g;

void *worker(void *arg) {
  free(g);
  g = 0;
  return 0;
}

int main(void) {
  pthread_t t;
  g = malloc(sizeof(int));
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, 0);
  return 0;
}
