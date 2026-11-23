/* Main waits in pthread_join for a thread that ends: every execution ends. */
#include <pthread.h>
int x = 0;
void *set(void *a) {
  x = 1;
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, set, 0);
  pthread_join(t, 0);
  return x - 1;
}
