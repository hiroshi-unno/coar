/* Two threads store through one pointer to a heap object that the rewriting
   keeps in a byte region; its multi-byte store helper is an atomic region of
   the rewriting's own, not the program's, so the stores still race. */
#include <pthread.h>
#include <stdlib.h>
long long *p;
void *t(void *a) {
  *p = 1;
  return 0;
}
int main(void) {
  p = malloc(sizeof(long long));
  char *c = (char *)p;
  c[0] = 0;
  pthread_t h;
  pthread_create(&h, 0, t, 0);
  *p = 2;
  pthread_join(h, 0);
  return 0;
}
