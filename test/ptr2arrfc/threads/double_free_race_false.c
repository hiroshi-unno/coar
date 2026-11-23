/* p2a-mode: memory-safety */
/* The control of the safety-mode groups: two threads release the same block
   without a lock, so one of them releases a released block in some
   interleaving (valid-free is violated); making a release one step must not
   hide it. */
#include <pthread.h>
#include <stdlib.h>
int *shared;
void *work(void *arg) { free(shared); return 0; }
int main(void) {
  pthread_t t1, t2;
  shared = malloc(sizeof(int));
  pthread_create(&t1, 0, work, 0);
  pthread_create(&t2, 0, work, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
