/* Two threads increment an _Atomic counter: atomic accesses do not race. */
#include <pthread.h>
_Atomic int n = 0;
void *t(void *x) { n++; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t, 0);
  pthread_create(&b, 0, t, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return n;
}
