/* Two threads only read x: reads never conflict with reads. */
#include <pthread.h>
int x = 5;
int r1, r2;
void *t1(void *a) { r1 = x; return 0; }
void *t2(void *a) { r2 = x; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t1, 0);
  pthread_create(&b, 0, t2, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return r1 + r2;
}
