/* p2a-expect: normal=0 */
/* Expected: rewritten in every mode.  A program that creates threads gets
   the end checks of a safety mode (--memory-cleanup, and --memory-safety
   unless --memtrack-check=none) as atomic steps; this one allocates no heap
   block, so it gets none. */
#include <pthread.h>
int x = 0;
void *work(void *arg) { x = 1; return 0; }
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, work, 0);
  pthread_join(t, 0);
  return x == 1 ? 0 : 1;
}
