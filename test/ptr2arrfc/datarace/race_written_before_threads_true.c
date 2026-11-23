/* main fills x before any thread exists; the threads only read it. */
#include <pthread.h>
int x = 0;
int seen[2];
void *t1(void *a) { seen[0] = x; return 0; }
void *t2(void *a) { seen[1] = x; return 0; }
int main(void) {
  pthread_t a, b;
  x = 5;
  pthread_create(&a, 0, t1, 0);
  pthread_create(&b, 0, t2, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return seen[0] + seen[1];
}
