/* Two threads run the same function, which keeps its number in a block of
   alloca: the block is the thread's own, unless it is held in one global
   scalar (--scalar-cells), which two live calls would share. */
#include <pthread.h>
#include <alloca.h>
extern void reach_error(void);
int flag;
void *work(void *arg) {
  int id = arg != 0;
  int *p = alloca(sizeof(int));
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
