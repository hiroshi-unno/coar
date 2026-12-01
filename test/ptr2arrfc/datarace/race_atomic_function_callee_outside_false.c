/* inc runs inside an atomic function for the thread and outside any
   region for main. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void inc(void) { x = x + 1; }
void __VERIFIER_atomic_inc(void) { inc(); }
void *t(void *a) {
  __VERIFIER_atomic_inc();
  return 0;
}
int main(void) {
  pthread_t h;
  pthread_create(&h, 0, t, 0);
  inc();
  pthread_join(h, 0);
  return 0;
}
