/* p2a-expect: normal=0 memory-safety=0 memory-safety+reach-error=0 memory-cleanup=0 assume-safety=0 */
/* __VERIFIER_nondet_memory with a variable count into integer cells (int,
   unsigned short, an enum) of a static array and a heap block becomes one
   range function per region; the cells outside the range keep their values. */
#include <stdio.h>
#include <stdlib.h>
#include <stddef.h>
extern void __VERIFIER_nondet_memory(void *p, size_t n);
extern int __VERIFIER_nondet_int(void);
enum E { E0, E1, E2 };
int main(void) {
  int a[20];
  for (int i = 0; i < 20; i++) a[i] = i;
  int k = __VERIFIER_nondet_int() & 7;
  __VERIFIER_nondet_memory(a + 2, (size_t)k * sizeof(int));
  printf("%d %d\n", a[0] == 0 && a[1] == 1, a[19] == 19);
  unsigned short *h = malloc(16 * sizeof(unsigned short));
  if (!h) return 0;
  for (int i = 0; i < 16; i++) h[i] = 9;
  __VERIFIER_nondet_memory(h, (size_t)(k + 1) * sizeof(unsigned short));
  printf("%d\n", h[15] == 9);
  free(h);
  enum E e[70];
  for (int i = 0; i < 70; i++) e[i] = E2;
  __VERIFIER_nondet_memory(e, sizeof(e));
  printf("%d\n", (int)sizeof(e) > 0);
  return 0;
}
