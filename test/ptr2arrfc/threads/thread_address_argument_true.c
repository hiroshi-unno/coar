/* The address model with threads: each thread gets the address of its own
   cell packed in an integer inside a structure beside its number, makes a
   pointer of it again and writes through it.  The writes are to different
   cells and main reads them after joining, so reach_error is unreachable. */
#include <pthread.h>
extern void reach_error(void);
struct job { unsigned long where; long id; };
int cell1, cell2;
struct job j1, j2;
void *work(void *arg) {
  struct job *j = (struct job *)arg;
  int *p = (int *)j->where;
  *p = (int)j->id;
  return (void *)j->id;
}
int main(void) {
  pthread_t t1, t2;
  j1.where = (unsigned long)&cell1; j1.id = 1;
  j2.where = (unsigned long)&cell2; j2.id = 2;
  pthread_create(&t1, 0, work, &j1);
  pthread_create(&t2, 0, work, &j2);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (cell1 != 1 || cell2 != 2) reach_error();
  return 0;
}
