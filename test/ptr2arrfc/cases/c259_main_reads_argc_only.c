/* p2a-expect: normal=3 memory-safety=3 memory-safety+reach-error=3 memory-cleanup=3 assume-safety=3 */
/* main declared with argc and argv and reading argc only: argv is dropped
   and argc kept, main becoming `int main(int argc)`, since an index in
   place of argv would make `int main(int argc, int argv)`, which a compiler
   rejects as main. */
#include <stdlib.h>
int main(int argc, char **argv) {
  int *p = malloc(sizeof(int));
  *p = argc == 1 ? 3 : 5;
  int r = *p;
  free(p);
  return r;
}
