/* memset is one step (as the direct translation reads the input's memset):
   a reader that loads the word in one access (a byte region's load, itself
   one step) sees it all old or all new, unless the loop that models memset
   is not one atomic step.  (Reading two of its bytes in two accesses could
   straddle the memset whatever its atomicity.) */
#include <pthread.h>
#include <string.h>
extern void reach_error(void);
unsigned int word = 0;
void *writer(void *arg) { memset(&word, 1, sizeof word); return 0; }
void *reader(void *arg) {
  unsigned int *p = &word;
  unsigned int v = *p;
  if (v != 0u && v != 0x01010101u) reach_error();
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  unsigned char *bytes = (unsigned char *)&word;
  pthread_create(&t1, 0, writer, 0);
  pthread_create(&t2, 0, reader, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return bytes[0];
}
