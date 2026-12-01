/* A block-scope typedef named reach_error in the racy thread function. */
#include <pthread.h>
int x = 0;
void *t(void *a) { typedef int reach_error; reach_error v = 1; x = x + v; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t, 0);
  pthread_create(&b, 0, t, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return 0;
}
