/* A thread locks m, calls a function that unlocks it, then writes x; the
   other thread writes x holding m. */
#include <pthread.h>
int x = 0;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void release(void) { pthread_mutex_unlock(&m); }
void *t1(void *a) { pthread_mutex_lock(&m); release(); x = 1; return 0; }
void *t2(void *a) { pthread_mutex_lock(&m); x = 2; pthread_mutex_unlock(&m); return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t1, 0);
  pthread_create(&b, 0, t2, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return x;
}
