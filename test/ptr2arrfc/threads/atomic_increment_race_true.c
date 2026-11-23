/* Two threads increment an atomic counter: each n++ is one atomic step, so
   both increments count.  Read as two steps (a load, then a store), one
   increment can be lost. */
#include <pthread.h>
extern void reach_error(void);
_Atomic int n = 0;
void *inc(void *arg) { n++; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, inc, 0);
  pthread_create(&b, 0, inc, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  if (n != 2) reach_error();
  return 0;
}
