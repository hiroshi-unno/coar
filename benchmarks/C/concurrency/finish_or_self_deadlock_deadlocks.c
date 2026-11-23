/* On one branch the thread takes the same (non-recursive) mutex twice and
   waits for itself, with main waiting for it in pthread_join: a deadlock.
   On the other it ends.  No execution is infinite. */
#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void *twice(void *a) {
  if (__VERIFIER_nondet_int()) {
    pthread_mutex_lock(&m);
    pthread_mutex_lock(&m);
  }
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, twice, 0);
  pthread_join(t, 0);
  return 0;
}
