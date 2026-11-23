/* __VERIFIER_assume(0) inside an atomic region leaves its owner stuck with
   the region held, so no other thread runs again: main cannot read x = 1. */
#include <pthread.h>
extern void reach_error(void);
extern void __VERIFIER_assume(int);
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void *w(void *a) {
  __VERIFIER_atomic_begin();
  x = 1;
  __VERIFIER_assume(0);
  __VERIFIER_atomic_end();
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, w, 0);
  if (x == 1) reach_error();
  return 0;
}
