/* As thread_number_argument_true.c, but the thread whose packed number is 2
   reaches reach_error: the number read back from the pointer is the one
   that was packed. */
#include <pthread.h>
extern void reach_error(void);
int slot[3];
void *work(void *arg) {
  long id = (long)arg;
  slot[id] = (int)id;
  if (id == 2) reach_error();
  return (void *)(id + 1);
}
int main(void) {
  pthread_t t1, t2;
  long one = 1;
  pthread_create(&t1, 0, work, (void *)one);
  pthread_create(&t2, 0, work, (void *)(one + 1));
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
