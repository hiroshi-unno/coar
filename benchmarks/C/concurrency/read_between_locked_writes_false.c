/* The thread writes x twice under a mutex; main reads x without it before
   joining, and can see the first value: the error is reachable.  Running
   the two writes as one step would hide it. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void *twice(void *a) {
  pthread_mutex_lock(&m);
  x = 1;
  x = 2;
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, twice, 0);
  if (x == 1) reach_error();
  pthread_join(t, 0);
  return 0;
}
