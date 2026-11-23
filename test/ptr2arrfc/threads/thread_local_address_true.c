/* Two threads run the same function, whose local's address is taken: each
   call allocates the local's block from the region's next free index, so
   unless that allocation is one atomic step both can receive one block. */
#include <pthread.h>
extern void reach_error(void);
int flag;
static void set(int *p, int v) { *p = v; }
void *work(void *arg) {
  int id = arg != 0;
  int mine;
  set(&mine, id);
  flag = id;
  if (mine != id) reach_error();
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
