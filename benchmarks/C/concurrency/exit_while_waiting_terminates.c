/* Main returns while holding the mutex the thread waits for: the end of
   the process ends the thread, which counts as its end.  Every execution
   ends and nothing deadlocks. */
#include <pthread.h>
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void *waiter(void *a) {
  pthread_mutex_lock(&m);
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_mutex_lock(&m);
  pthread_create(&t, 0, waiter, 0);
  return 0;
}
