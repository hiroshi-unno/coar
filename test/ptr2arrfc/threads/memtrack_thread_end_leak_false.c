/* p2a-mode: memtrack
   A thread allocates a block, keeps it only in a local and ends: the block
   is lost when the thread's frame dies, before main returns. */
#include <pthread.h>
#include <stdlib.h>

void *worker(void *arg) {
  int *p = malloc(sizeof(int));
  if (p == 0)
    return 0;
  *p = 1;
  return 0;
}

int main(void) {
  pthread_t t;
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, 0);
  return 0;
}
