/* A __VERIFIER_atomic_ function called inside another: both are bracketed
   before inlining, so the inner end must not end the outer region, and x is
   1 only inside the outer one. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
void __VERIFIER_atomic_inner(void) { x = x + 0; }
void __VERIFIER_atomic_outer(void) { x = 1; __VERIFIER_atomic_inner(); x = 0; }
void *a(void *p) { __VERIFIER_atomic_outer(); return 0; }
void *b(void *p) { if (x == 1) reach_error(); return 0; }
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, a, 0);
  pthread_create(&t2, 0, b, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
