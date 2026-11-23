/* One thread holds the mutex for two statements; the other tries it once
   and fails while it is held: the error is reachable.  Moving the release
   up to the acquisition would hide the moment the mutex is held. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void *hold(void *a) {
  pthread_mutex_lock(&m);
  x = 1;
  pthread_mutex_unlock(&m);
  return 0;
}
void *try(void *a) {
  if (pthread_mutex_trylock(&m) != 0) reach_error();
  else pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, hold, 0);
  pthread_create(&t2, 0, try, 0);
  return 0;
}
