/* Expected: refused (exit status 2), kind pthread-object. A mutex reached
   through a pointer of the program: its address is stored, so the mutex
   would live in a region and the lock functions would receive an index. */
#include <pthread.h>
pthread_mutex_t m;
int x = 0;
void *work(void *arg) {
  pthread_mutex_t *mp = &m;
  pthread_mutex_lock(mp);
  x = x + 1;
  pthread_mutex_unlock(mp);
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, work, 0);
  pthread_join(t, 0);
  return x == 1 ? 0 : 1;
}
