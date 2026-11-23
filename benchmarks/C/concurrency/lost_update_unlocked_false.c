/* Two threads increment a shared counter without a lock.  The increment is
   a read and a write, so one update can be lost: the error is reachable.
   A model that makes a statement one step would miss it. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
void *inc(void *a) { x = x + 1; return 0; }
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, inc, 0);
  pthread_create(&t2, 0, inc, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (x != 2) reach_error();
  return 0;
}
