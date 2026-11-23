/* y is touched by main alone, before and after the thread runs; the thread
   touches z alone. */
#include <pthread.h>
int y = 0;
int z = 0;
void *t(void *a) { z = z + 1; return 0; }
int main(void) {
  pthread_t h;
  y = 1;
  pthread_create(&h, 0, t, 0);
  y = y + 1;
  pthread_join(h, 0);
  return y + z;
}
