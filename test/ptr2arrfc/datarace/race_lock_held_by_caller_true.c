/* The access is in a helper; every call of the helper holds m. */
#include <pthread.h>
int x = 0;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void bump(void) { x = x + 1; }
void *t(void *a) {
  for (int i = 0; i < 2; i++) {
    pthread_mutex_lock(&m);
    bump();
    pthread_mutex_unlock(&m);
  }
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t, 0);
  pthread_create(&b, 0, t, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return x;
}
