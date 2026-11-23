/* Two threads add to a counter with GCC's __atomic_fetch_add: one atomic
   read-modify-write each, so both additions count.  Read as two steps, one
   can be lost. */
#include <pthread.h>
extern void reach_error(void);
int v = 0;
void *add(void *arg) { __atomic_fetch_add(&v, 1, __ATOMIC_SEQ_CST); return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, add, 0);
  pthread_create(&b, 0, add, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  if (v != 2) reach_error();
  return 0;
}
