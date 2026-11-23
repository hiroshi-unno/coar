/* A thread writes x while main reads it with no synchronisation: the two
   accesses can be next at once. */
#include <pthread.h>
int x = 0;
void *t(void *a) { x = 1; return 0; }
int main(void) {
  pthread_t h;
  pthread_create(&h, 0, t, 0);
  int r = x;
  pthread_join(h, 0);
  return r;
}
