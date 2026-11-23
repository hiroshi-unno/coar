/* One thread copies the whole structure, the other writes one of its fields:
   the copy reads that field. */
#include <pthread.h>
struct s { int a; int b; } s, c;
void *t0(void *x) { c = s; return 0; }
void *t1(void *x) { s.b = 2; return 0; }
int main(void) {
  pthread_t h0, h1;
  pthread_create(&h0, 0, t0, 0);
  pthread_create(&h1, 0, t1, 0);
  pthread_join(h0, 0);
  pthread_join(h1, 0);
  return c.a;
}
