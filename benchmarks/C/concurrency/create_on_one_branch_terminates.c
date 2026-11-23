/* The thread is created on one branch only; where it is not created it is
   asked nothing.  Every execution ends. */
#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
int x = 0;
void *set(void *a) {
  x = 1;
  return 0;
}
int main(void) {
  pthread_t t;
  if (__VERIFIER_nondet_int()) {
    pthread_create(&t, 0, set, 0);
    pthread_join(t, 0);
  }
  return 0;
}
