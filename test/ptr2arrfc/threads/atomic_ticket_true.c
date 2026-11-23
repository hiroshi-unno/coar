/* Two threads take a ticket with m = t++ (the ticket lock's step): one
   atomic read-modify-write, so the tickets differ.  Read as two steps, both
   can take ticket 0. */
#include <pthread.h>
extern void reach_error(void);
_Atomic int t = 0;
int m1 = -1, m2 = -1;
void *take1(void *arg) { m1 = t++; return 0; }
void *take2(void *arg) { m2 = t++; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, take1, 0);
  pthread_create(&b, 0, take2, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  if (m1 == m2) reach_error();
  return 0;
}
