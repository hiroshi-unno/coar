/* p2a-mode: memtrack
   A thread takes the only pointer to a block into a local, clears the
   global and runs for ever; main returns meanwhile.  The thread's frame has
   not returned, so its local is a root when the process ends, and at every
   check in its loop: nothing is lost.  A check that did not see the other
   thread's local would report the block lost. */
#include <pthread.h>
#include <stdlib.h>

int *g;
int taken;

void *worker(void *arg) {
  int *p = g;
  g = 0;
  taken = 1;
  while (1) {
    *p = *p + 1;
  }
  return 0;
}

int main(void) {
  pthread_t t;
  g = malloc(sizeof(int));
  if (g == 0)
    return 0;
  *g = 0;
  pthread_create(&t, 0, worker, 0);
  while (!taken) {
  }
  return 0;
}
