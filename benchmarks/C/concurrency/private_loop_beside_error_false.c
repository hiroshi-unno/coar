/* t1 increments, forever, a global no other thread touches; main calls
   reach_error right after creating t1.  The error is reachable.  A
   reduction that kept choosing t1 because its steps commute with
   everything would go round t1's loop and never let main run. */
#include <pthread.h>
extern void reach_error(void);
unsigned p = 0;
void *spin(void *a) {
  while (1) {
    p = p + 1u;
  }
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, spin, 0);
  reach_error();
  return 0;
}
