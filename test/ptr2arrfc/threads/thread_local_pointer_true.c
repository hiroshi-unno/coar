/* Two threads run a function whose local is reached through a local
   pointer: dereferenced directly, the local stays the thread's own (out of
   the regions, where every access would be a step).  reach_error is not
   reachable. */
#include <pthread.h>
extern void reach_error(void);
int flag;
void *work(void *arg) {
  int id = arg != 0;
  int mine;
  int *p = &mine;
  *p = id;
  flag = id;
  if (*p != id) reach_error();
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, work, 0);
  pthread_create(&t2, 0, work, &flag);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
