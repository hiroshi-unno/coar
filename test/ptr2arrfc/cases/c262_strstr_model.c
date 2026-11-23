/* p2a-expect: normal=0 memory-safety=0 memory-safety+reach-error=0 memory-cleanup=0 memory-cleanup+reach-error=0 assume-safety=0 */
/* strstr over character arrays: a match in the middle, a match at the end,
   a partial match followed by the real one, no match (a needle longer than
   what is left), the empty needle, and a needle held in an array. */
#include <string.h>
int main(void) {
  char h[16] = "abcabd";
  char n[4] = "abd";
  char *p = strstr(h, "ca");
  char *q = strstr(h, n);
  char *r = strstr(h, "bdx");
  char *s = strstr(h, "");
  char *t = strstr(h, "d");
  return (p == h + 2 && q == h + 3 && r == 0 && s == h && t == h + 5) ? 0 : 1;
}
