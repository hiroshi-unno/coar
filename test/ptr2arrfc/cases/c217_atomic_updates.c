/* p2a-expect: normal=0 */
/* C11 atomic objects read as plain ones, their one-step updates made atomic
   regions: an increment and a compound assignment as statements, the old
   value of t++ stored by an assignment and by a declaration, an element of
   an atomic array reached through a shared pointer and index (the address
   computed before the region), a compound assignment whose operand is a
   shared object (read before the region).  Left two steps: x = x + 1.  A
   loop counter the for clause declares is not the atomic global of the
   same name.  The specifier form _Atomic(T) and an atomic typedef too. */
#include <stdlib.h>
typedef _Atomic int atomic_counter;
_Atomic int n, t, i;
_Atomic(unsigned) u;
atomic_counter c;
_Atomic int x;
_Atomic int *A;
int k = 2;
int g = 5;
int main(void) {
  A = malloc(4 * sizeof *A);
  for (int j = 0; j < 4; j++) A[j] = 10 * j;
  n++;
  n += g;
  int m1 = t++;
  int m2;
  m2 = t++;
  A[k]--;
  x = x + 1;
  for (int i = 0; i < 3; i++) c++;
  u -= 1;
  i = 7;
  int r = n + m1 + m2 + t + A[k] + x + c + (int)(u + 1) + i;
  free(A);
  return r == 6 + 0 + 1 + 2 + 19 + 1 + 3 + 0 + 7 ? 0 : 1;
}
