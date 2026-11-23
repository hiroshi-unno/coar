/* main reads x after creating t1, which writes x once.  The error needs
   t1's write before main's read.  A reduction that took a read as
   independent of another thread's write of the same global would run
   main's read first and miss it. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
void *set(void *a) {
  x = 1;
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, set, 0);
  if (x == 1) reach_error();
  return 0;
}
