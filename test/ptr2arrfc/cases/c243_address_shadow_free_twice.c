/* The address model in a safety mode: a block released through a pointer
   made from an integer, then released again through the pointer itself. */
#include <stdlib.h>
int main(void) {
  char *p = malloc(8);
  if (!p) return 0;
  unsigned long t = (unsigned long)p;
  free((void *)t);
  free(p);
  return 0;
}
