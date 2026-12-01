/* A goto from before the region lands on the write inside it: on that path
   the write is not atomic. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
int skip = 1;
void *t(void *a) {
  if (skip)
    goto L;
  __VERIFIER_atomic_begin();
L:
  x = 1;
  __VERIFIER_atomic_end();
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
