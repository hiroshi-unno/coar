/* Two threads write different fields of one structure: different memory
   locations. */
#include <pthread.h>
struct s { int a; int b; } s;
void *t0(void *x) { s.a = 1; return 0; }
void *t1(void *x) { s.b = 2; return 0; }
int main(void) {
  pthread_t h0, h1;
  pthread_create(&h0, 0, t0, 0);
  pthread_create(&h1, 0, t1, 0);
  pthread_join(h0, 0);
  pthread_join(h1, 0);
  return s.a + s.b;
}
