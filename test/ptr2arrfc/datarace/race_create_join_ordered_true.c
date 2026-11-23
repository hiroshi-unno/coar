/* main writes x before the thread exists and reads it after the thread has
   ended; the thread reads and writes x in between. */
#include <pthread.h>
int x = 0;
void *t(void *a) { x = x + 2; return 0; }
int main(void) {
  pthread_t h;
  x = 1;
  pthread_create(&h, 0, t, 0);
  pthread_join(h, 0);
  return x;
}
