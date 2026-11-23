/* On one branch the thread loops forever, with main waiting for it in
   pthread_join; on the other it ends.  Nothing deadlocks. */
#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
void *maybe_spin(void *a) {
  if (__VERIFIER_nondet_int()) {
    while (1) {
    }
  }
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, maybe_spin, 0);
  pthread_join(t, 0);
  return 0;
}
