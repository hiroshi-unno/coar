/* Main holds the mutex while it creates the thread, which waits for it;
   main then releases it.  The wait is temporary: every execution ends. */
#include <pthread.h>
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
int x = 0;
void *waiter(void *p) {
  pthread_mutex_lock(&m);
  x = 2;
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_mutex_lock(&m);
  pthread_create(&t, 0, waiter, 0);
  x = 1;
  pthread_mutex_unlock(&m);
  pthread_join(t, 0);
  return 0;
}
