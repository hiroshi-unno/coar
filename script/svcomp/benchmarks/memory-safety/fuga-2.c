#include <stdlib.h>

int main() {
  int *p = (int *)malloc(sizeof(int));
  if (!p)
    return 0;
  free(p);
  // use-after-free (unsafe)
  *p = 1;
  return 0;
}
