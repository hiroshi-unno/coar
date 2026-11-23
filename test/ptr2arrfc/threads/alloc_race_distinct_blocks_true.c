/* Two threads each allocate a block and read back what they wrote: the
   allocator's next free index is read and advanced by both, so unless an
   allocation is one atomic step they can receive the same block and one
   thread reads the other's number. */
#include <pthread.h>
#include <stdlib.h>
extern void reach_error(void);
void *work(void *arg) {
  int id = arg != 0;
  int *p = malloc(sizeof(int));
  if (p == 0) return 0;
  *p = id;
  if (*p != id) reach_error();
  return 0;
}
int one;
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, work, 0);
  pthread_create(&t2, 0, work, &one);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
