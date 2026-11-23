/* The thread may run before main returns: the error is reachable.  Main's
   return ends every thread, so it must be a step of its own; folded into
   the segment of the pthread_create before it, the thread would never run. */
#include <pthread.h>
extern void reach_error(void);
void *fail(void *a) {
  reach_error();
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, fail, 0);
  return 0;
}
