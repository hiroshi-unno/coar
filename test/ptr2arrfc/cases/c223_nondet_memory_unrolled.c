/* p2a-expect: normal=0 memory-safety=0 memory-safety+reach-error=0 memory-cleanup=0 assume-safety=0 */
/* __VERIFIER_nondet_memory with a small constant count is one draw per byte,
   with a large or variable count a loop; both write only the bytes named. */
#include <stdio.h>
#include <stddef.h>
extern void __VERIFIER_nondet_memory(void *p, size_t n);
struct A { int x; int y; };
int main(void) {
  struct A a = {1, 2};
  __VERIFIER_nondet_memory(&a, sizeof(a));
  printf("%d %d\n", a.x == a.y, a.x != 1 || a.y != 2);
  char buf[100];
  for (int i = 0; i < 100; i++) buf[i] = 7;
  __VERIFIER_nondet_memory(buf, 100);
  __VERIFIER_nondet_memory(buf, 3);
  int n = buf[50] & 3;
  __VERIFIER_nondet_memory(buf + 10, n);
  printf("%d\n", buf[99] == 7);
  return 0;
}
