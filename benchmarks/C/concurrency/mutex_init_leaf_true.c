/* pthread_mutex_init and pthread_mutex_destroy declared __leaf__, as glibc
   declares them when the preprocessor presents itself as GCC (a program
   rewritten by Ptr2ArrFC carries such declarations): clang marks their
   calls nocallback, a promise that holds of them. */
#include <pthread.h>
extern int pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *)
    __attribute__((__nothrow__, __leaf__));
extern int pthread_mutex_destroy(pthread_mutex_t *) __attribute__((__nothrow__, __leaf__));
extern void reach_error(void);
int x = 0;
pthread_mutex_t m;
void *inc(void *a) {
  pthread_mutex_lock(&m);
  x = x + 1;
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_mutex_init(&m, 0);
  pthread_create(&t1, 0, inc, 0);
  pthread_create(&t2, 0, inc, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  pthread_mutex_destroy(&m);
  if (x != 2) reach_error();
  return 0;
}
