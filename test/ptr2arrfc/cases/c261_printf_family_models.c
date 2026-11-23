/* p2a-expect: normal=0 assume-safety=0 memory-safety=0 memory-cleanup=0 */
/* The models of sprintf, snprintf, sscanf and fopen, and __builtin_prefetch
   removed.  The formats here are ones the exact printf model writes, so
   the outputs are those of the C library; sscanf's stored value is
   arbitrary, so only what holds of every run is tested: the length
   snprintf writes is below its bound, sprintf's result is the length of
   what it wrote, sscanf stores at most its one conversion, fopen's stream
   is NULL or not.  The memory-checking modes take the same calls (sscanf
   reading its string first).  The differential run reports DIFF on the
   number of nondeterministic draws, with the same status. */
#include <stdio.h>
#include <string.h>
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int n = __VERIFIER_nondet_int();
  int a[4] = { 1, 2, 3, 4 };
  __builtin_prefetch(&a[1]);
  __builtin_prefetch(&a[2], 1, 3);
  int k = 0;
  int m = sscanf("12", "%d", &k);
  char b[4];
  int r = snprintf(b, sizeof b, "%d", n);
  char c[16];
  int s = sprintf(c, "%u:%c", (unsigned) n, 'x');
  FILE *fp = fopen("in.txt", "r");
  int open = fp != NULL;
  return (m <= 1 && r >= 0 && strlen(b) <= 3 && s >= 0 && s <= 12 && strlen(c) == (size_t) s
          && a[1] == 2 && open <= 1) ? 0 : 1;
}
