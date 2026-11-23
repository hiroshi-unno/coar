/* p2a-expect: normal=0 */
/* Threads that receive pointers of the program: two threads get the
   addresses of the cells of an array of main's (an object of main, allocated
   before any thread exists) and a third the address of a global structure,
   each through pthread_create's argument, which becomes an index, and the
   start function's parameter an int.  The handles are elements of an array,
   written through their addresses; a mutex guards a counter.  After the
   joins main sees every write: reach_error is not reachable. */
#include <pthread.h>
extern void reach_error(void);
struct pair { int a; int b; };
struct pair shared = { 0, 0 };
pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
int count = 0;
void *fill(void *arg) {
  int *cell = arg;
  *cell = 7;
  pthread_mutex_lock(&lock);
  count = count + 1;
  pthread_mutex_unlock(&lock);
  return 0;
}
void *bump(void *arg) {
  struct pair *p = (struct pair *)arg;
  p->b = p->a + 1;
  pthread_mutex_lock(&lock);
  count = count + 1;
  pthread_mutex_unlock(&lock);
  return 0;
}
int main(void) {
  int cells[2] = { 0, 0 };
  pthread_t t[3];
  shared.a = 4;
  pthread_create(&t[0], 0, fill, &cells[0]);
  pthread_create(&t[1], 0, fill, &cells[1]);
  pthread_create(&t[2], 0, bump, &shared);
  pthread_join(t[0], 0);
  pthread_join(t[1], 0);
  pthread_join(t[2], 0);
  if (cells[0] != 7 || cells[1] != 7 || shared.b != 5 || count != 3) reach_error();
  return 0;
}
