/* p2a-expect: normal=77 */
/* The falsifier of c203: a thread writes through the pointer it is given,
   and main calls reach_error once it sees the write after the join, so
   reach_error is reached in every execution.  A translation that bound the
   start function's parameter to another cell, or that lost the argument,
   would leave the cell 0 and make reach_error unreachable. */
#include <pthread.h>
extern void reach_error(void);
void *set(void *arg) {
  int *cell = arg;
  *cell = 1;
  return 0;
}
int main(void) {
  int other = 0;
  int cell = 0;
  pthread_t t;
  int *p = &other;
  *p = 2;
  pthread_create(&t, 0, set, &cell);
  pthread_join(t, 0);
  if (cell == 1 && other == 2) reach_error();
  return 0;
}
