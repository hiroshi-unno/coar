/* The region opened before the loop ends in its first round; the forward
   goto of the second round reaches the write outside any region. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void *t(void *a) {
  int n = 2;
  __VERIFIER_atomic_begin();
  while (n > 0) {
    n--;
    if (n == 0)
      goto L;
    __VERIFIER_atomic_end();
    continue;
  L:
    x = 1;
  }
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
