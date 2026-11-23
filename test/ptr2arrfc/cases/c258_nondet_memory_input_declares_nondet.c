/* p2a-expect: normal=0 memory-safety=0 memory-safety+reach-error=0 memory-cleanup=0 assume-safety=0 */
/* __VERIFIER_nondet_memory on a structure, in a program that declares
   __VERIFIER_nondet_uchar itself: the function the model adds draws its
   bytes with the program's own declaration, which comes after it in the
   output, so it needs a declaration ahead of it (a compiler rejects a call
   to an undeclared function followed by its prototype). */
#include <stdio.h>
#include <stddef.h>
struct A { int x; int y; };
extern void __VERIFIER_nondet_memory(void *p, size_t n);
extern unsigned char __VERIFIER_nondet_uchar(void);
int main(void) {
  struct A a = {1, 2};
  __VERIFIER_nondet_memory(&a, sizeof(a));
  unsigned char c = __VERIFIER_nondet_uchar();
  printf("%d %d %d\n", a.x == a.y, a.x != 1 || a.y != 2, c < 255);
  return 0;
}
