/* The region ends early on one branch: the write there is not atomic. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
int c = 1;
void *t(void *a) {
  __VERIFIER_atomic_begin();
  if (c) {
    __VERIFIER_atomic_end();
    x = 1;
  } else {
    x = 2;
    __VERIFIER_atomic_end();
  }
  return 0;
}
int main(void) {
  pthread_t h;
  pthread_create(&h, 0, t, 0);
  __VERIFIER_atomic_begin();
  x = 3;
  __VERIFIER_atomic_end();
  pthread_join(h, 0);
  return 0;
}
