/* Three threads, an array of handles, a mutex. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void *inc(void *a) {
  pthread_mutex_lock(&m);
  x = x + 1;
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t[3];
  pthread_create(&t[0], 0, inc, 0);
  pthread_create(&t[1], 0, inc, 0);
  pthread_create(&t[2], 0, inc, 0);
  pthread_join(t[0], 0);
  pthread_join(t[1], 0);
  pthread_join(t[2], 0);
  if (x != 3) reach_error();
  return 0;
}
