/* The region is ended by a callee, so the write after the call is not
   atomic. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void leave(void) { __VERIFIER_atomic_end(); }
void *t(void *a) {
  __VERIFIER_atomic_begin();
  leave();
  x = 1;
  return 0;
}
int main(void) {
  pthread_t h;
  pthread_create(&h, 0, t, 0);
  __VERIFIER_atomic_begin();
  x = 2;
  __VERIFIER_atomic_end();
  pthread_join(h, 0);
  return 0;
}
