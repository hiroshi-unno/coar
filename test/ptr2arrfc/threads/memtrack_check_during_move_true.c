/* p2a-mode: memtrack
   A thread moves the only pointer to a block back and forth between two
   globals for ever, one of them always holding it; main returns meanwhile.
   A check that another thread's steps could interleave with may read x
   while the pointer is in y and y after it has moved back to x, and report
   the block lost. */
#include <pthread.h>
#include <stdlib.h>

int *x, *y;

void *worker(void *arg) {
  while (1) {
    y = x;
    x = 0;
    x = y;
    y = 0;
  }
  return 0;
}

int main(void) {
  pthread_t t;
  x = malloc(sizeof(int));
  pthread_create(&t, 0, worker, 0);
  return 0;
}
