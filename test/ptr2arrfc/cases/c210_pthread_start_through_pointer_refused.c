/* Expected: refused (exit status 2), kind pthread-start-function. The start
   function is a function pointer chosen at run time, not a function named
   directly: a function number would reach pthread_create. */
#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
int x = 0;
void *one(void *arg) { x = 1; return 0; }
void *two(void *arg) { x = 2; return 0; }
int main(void) {
  void *(*start)(void *) = __VERIFIER_nondet_int() ? one : two;
  pthread_t t;
  pthread_create(&t, 0, start, 0);
  pthread_join(t, 0);
  return x == 0 ? 1 : 0;
}
