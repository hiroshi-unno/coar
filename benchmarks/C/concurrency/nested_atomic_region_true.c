/* An atomic region nested in another (as a __VERIFIER_atomic_ function
   called inside a region would be): x is 1 only inside the outer region,
   so the other thread never sees it if the outer region stays atomic. */
#include <pthread.h>
extern void reach_error(void);
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void *a(void *p) {
  __VERIFIER_atomic_begin();
  x = 1;
  __VERIFIER_atomic_begin();
  __VERIFIER_atomic_end();
  x = 0;
  __VERIFIER_atomic_end();
  return 0;
}
void *b(void *p) { if (x == 1) reach_error(); return 0; }
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, a, 0);
  pthread_create(&t2, 0, b, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
