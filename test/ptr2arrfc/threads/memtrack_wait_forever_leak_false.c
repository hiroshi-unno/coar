/* p2a-mode: memtrack
   A thread loses a block and then waits for ever for a mutex main holds,
   while main waits for ever for the thread: no execution ends and none
   loops, so only a check before a waiting call finds the block lost. */
#include <pthread.h>
#include <stdlib.h>

pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;

void *worker(void *arg) {
  int *p = malloc(sizeof(int));
  p = 0;
  pthread_mutex_lock(&m);
  pthread_mutex_unlock(&m);
  return 0;
}

int main(void) {
  pthread_t t;
  pthread_mutex_lock(&m);
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, 0);
  pthread_mutex_unlock(&m);
  return 0;
}
