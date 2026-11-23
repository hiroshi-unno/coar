/* Each thread gets its number packed into pthread_create's pointer
   argument and returns a number packed into its result; no pointer is
   dereferenced.  Thread k writes only slot k, so reach_error is not
   reachable. */
#include <pthread.h>
extern void reach_error(void);
int slot[3];
void *work(void *arg) {
  long id = (long)arg;
  slot[id] = (int)id;
  if (slot[id] != id) reach_error();
  return (void *)(id + 1);
}
int main(void) {
  pthread_t t1, t2;
  long one = 1;
  pthread_create(&t1, 0, work, (void *)one);
  pthread_create(&t2, 0, work, (void *)(one + 1));
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (slot[0] != 0) reach_error();
  return 0;
}
