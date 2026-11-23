/* p2a-mode: memtrack
   a thread allocates into a global while main may check memtrack: between
   the allocation and the write, the block is held only by the thread's
   register, which is no leak. */
#include <pthread.h>
#include <stdlib.h>

char *v;

void *worker(void *arg) {
  v = malloc(8);
  return 0;
}

int main(void) {
  pthread_t t;
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, 0);
  return 0;
}
