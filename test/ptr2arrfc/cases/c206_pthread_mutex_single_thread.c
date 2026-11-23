/* p2a-expect: normal=0 memory-safety=0 memory-safety+reach-error=0 memory-cleanup=0 assume-safety=0 */
/* A program that uses mutexes and creates no thread: a local mutex
   initialised, locked, tried and destroyed, and an element of a local array
   of mutexes chosen by an index.  The pthread objects stay variables in
   every mode (the safety modes add no shadow to them; the index of the array
   is checked as any subscript of an array outside the regions), and an
   object of the program next to them is still an object. */
#include <pthread.h>
int main(void) {
  pthread_mutex_t m;
  pthread_mutex_t ms[3];
  int data = 5;
  int *p = &data;
  int i = 2;
  if (pthread_mutex_init(&m, 0) != 0) return 1;
  if (pthread_mutex_init(&ms[i], 0) != 0) return 1;
  pthread_mutex_lock(&m);
  *p = *p + 1;
  if (pthread_mutex_trylock(&ms[i]) != 0) return 2;
  pthread_mutex_unlock(&ms[i]);
  pthread_mutex_unlock(&m);
  pthread_mutex_destroy(&ms[i]);
  pthread_mutex_destroy(&m);
  return data == 6 ? 0 : 3;
}
