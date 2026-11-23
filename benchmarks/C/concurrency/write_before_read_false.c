/* main writes x after creating t1, which reads it.  The error needs t1's
   read before main's write.  A reduction that took a write as independent
   of another thread's read of the same global would run main's write
   first and miss it. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
void *check(void *a) {
  if (x == 0) reach_error();
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, check, 0);
  x = 1;
  return 0;
}
