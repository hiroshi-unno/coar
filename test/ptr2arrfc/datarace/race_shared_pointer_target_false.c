/* One thread writes x through a global pointer, the other reads x directly. */
#include <pthread.h>
int x = 0;
int *p = &x;
int r;
void *t0(void *a) { *p = 1; return 0; }
void *t1(void *a) { r = x; return 0; }
int main(void) {
  pthread_t h0, h1;
  pthread_create(&h0, 0, t0, 0);
  pthread_create(&h1, 0, t1, 0);
  pthread_join(h0, 0);
  pthread_join(h1, 0);
  return r;
}
