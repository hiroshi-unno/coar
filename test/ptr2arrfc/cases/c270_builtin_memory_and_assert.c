/* p2a-expect: normal=0 memory-safety=0 memory-cleanup=0 assume-safety=0 */
/* GCC's __builtin_memcpy, __builtin_memmove, __builtin_memset and
   __builtin_memcmp are the library functions; a call of __assert_fail
   (assert's expansion in glibc) that is not reached. */
#include <assert.h>
int main(void) {
  char a[8] = "abcdefg", b[8];
  __builtin_memcpy(b, a, 8);
  __builtin_memmove(b + 1, b, 3);
  __builtin_memset(a, 'x', 2);
  assert(b[1] == 'a');
  if (__builtin_memcmp(b, "aabcefg", 8) != 0) return 1;
  return a[0] == 'x' && a[2] == 'c' ? 0 : 2;
}
