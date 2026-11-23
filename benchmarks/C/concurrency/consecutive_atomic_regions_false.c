/* Two atomic regions one after the other, not nested: x is 1 between them,
   where the other thread may see it.  Flattening nested regions must keep
   both. */
#include <pthread.h>
extern void reach_error(void);
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void *a(void *p) {
  __VERIFIER_atomic_begin();
  x = 1;
  __VERIFIER_atomic_end();
  __VERIFIER_atomic_begin();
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
