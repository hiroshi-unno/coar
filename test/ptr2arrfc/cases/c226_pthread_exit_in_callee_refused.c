/* p2a-expect: normal=0 */
/* Expected: refused (exit status 2), kind concurrency, with valid-memtrack
   or valid-memcleanup checked: pthread_exit in a function that is not a
   start function would end the thread with its callers' frames still
   roots.  Rewritten in the normal mode and with --memtrack-check=none. */
#include <pthread.h>
#include <stdlib.h>
int *g;
void quit(void) { pthread_exit(0); }
void *work(void *arg) { g = malloc(sizeof(int)); quit(); return 0; }
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, work, 0);
  pthread_join(t, 0);
  free(g);
  return 0;
}
