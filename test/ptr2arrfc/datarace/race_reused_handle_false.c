/* One handle names two threads; joining it waits for the second only, and
   main then writes x while the first may still write it. */
#include <pthread.h>
int x = 0;
void *t1(void *a) { x = 2; return 0; }
void *t2(void *a) { return 0; }
int main(void) {
  pthread_t h;
  pthread_create(&h, 0, t1, 0);
  pthread_create(&h, 0, t2, 0);
  pthread_join(h, 0);
  x = 1;
  return x;
}
