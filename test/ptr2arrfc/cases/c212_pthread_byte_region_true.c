/* p2a-expect: normal=0 */
/* A program that creates threads and whose object is read both as an int and
   as its bytes: the region is a byte region, where one int access is four
   byte accesses, made one atomic region.  reach_error is not reachable. */
#include <pthread.h>
extern void reach_error(void);
unsigned int word = 0;
void *work(void *arg) { word = 0x01020304u; return 0; }
int main(void) {
  pthread_t t;
  unsigned char *bytes = (unsigned char *)&word;
  pthread_create(&t, 0, work, 0);
  pthread_join(t, 0);
  if (bytes[0] != 4) reach_error();
  return 0;
}
