/* p2a-expect: normal=0 */
/* Expected: refused (exit status 2), kind concurrency, with valid-memtrack
   checked: the start function's parameter may point into the heap and is a
   root while the thread runs, but pthread_create passes no shadow for it.
   Rewritten in the normal mode and with --memtrack-check=none. */
#include <pthread.h>
#include <stdlib.h>
void *work(void *arg) { return 0; }
int main(void) {
  pthread_t t;
  int *p = malloc(sizeof(int));
  pthread_create(&t, 0, work, p);
  pthread_join(t, 0);
  free(p);
  return 0;
}
