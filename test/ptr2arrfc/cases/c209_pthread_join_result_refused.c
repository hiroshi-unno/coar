/* Expected: refused (exit status 2), kind pthread-result. A join that reads
   the thread's result: the start function returns a pointer of the program
   (an index once translated), which no rule carries to the join's slot. */
#include <pthread.h>
int g = 3;
void *give(void *arg) { return &g; }
int main(void) {
  pthread_t t;
  void *r;
  pthread_create(&t, 0, give, 0);
  pthread_join(t, &r);
  return *(int *)r == 3 ? 0 : 1;
}
