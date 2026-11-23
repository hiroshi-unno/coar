/* The same two writes, read only after the join: x is 2 there, and the
   writes can run as one step since nothing else reads x meanwhile. */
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
  pthread_join(t, 0);
  if (x != 2) reach_error();
  return 0;
}
