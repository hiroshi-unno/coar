/* p2a-expect: normal=0 */
/* A program with function pointers of its own, made function numbers, that
   also creates a thread: the start function stays a function named
   directly, and pthread_create's declaration keeps its function pointer
   parameter, while the thread itself calls through a function pointer. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
static int twice(int v) { return 2 * v; }
static int thrice(int v) { return 3 * v; }
int (*op)(int) = twice;
void *work(void *arg) {
  x = op(x + 1);
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, work, 0);
  pthread_join(t, 0);
  op = thrice;
  if (op(x) != 6) reach_error();
  return 0;
}
