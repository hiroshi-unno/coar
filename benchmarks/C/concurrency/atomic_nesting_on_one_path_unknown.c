/* A region opened on one path only, then another region: the second is
   nested on one path and outermost on the other, which no deletion of
   calls keeps both readings of, so the input is refused. */
#include <pthread.h>
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void *a(void *p) {
  int c = __VERIFIER_nondet_int();
  if (c) __VERIFIER_atomic_begin();
  __VERIFIER_atomic_begin();
  x = 1;
  __VERIFIER_atomic_end();
  x = 0;
  if (c) __VERIFIER_atomic_end();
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
