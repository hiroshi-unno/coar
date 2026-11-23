/* p2a-expect: normal=0 */
/* A function a created thread runs allocates a block and has a local whose
   address is taken: each allocation reads and advances the region's next
   free index, and is one atomic region, so two threads never receive the
   same block.  reach_error is not reachable. */
#include <pthread.h>
#include <stdlib.h>
extern void reach_error(void);
int total = 0;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static void add(int *v) { pthread_mutex_lock(&m); total = total + *v; pthread_mutex_unlock(&m); }
void *work(void *arg) {
  int *block = malloc(sizeof(int));
  int local = 1;
  if (block == 0) return 0;
  *block = 1;
  add(block);
  add(&local);
  free(block);
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, work, 0);
  pthread_create(&t2, 0, work, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (total != 4) reach_error();
  return 0;
}
