/* p2a-mode: memory-safety */
/* Two threads call a function returning a pointer, one to a one-int block,
   the other to a four-int block, and each writes the last cell of its own
   block: no violation is reachable, unless the shadow of a result passes
   through a global that the other thread's call overwrites before it is
   read. */
#include <pthread.h>
#include <stdlib.h>
int *one;
int *four;
static int *pick(int wide) { return wide ? four : one; }
void *narrow(void *arg) { int *p = pick(0); p[0] = 1; return 0; }
void *wide(void *arg) { int *p = pick(1); p[3] = 1; return 0; }
int main(void) {
  pthread_t t1, t2;
  one = malloc(sizeof(int));
  four = malloc(4 * sizeof(int));
  if (one == 0 || four == 0) return 0;
  pthread_create(&t1, 0, narrow, 0);
  pthread_create(&t2, 0, wide, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
