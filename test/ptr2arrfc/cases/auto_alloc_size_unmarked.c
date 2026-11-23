/* p2a-expect: normal=0 */
/* --integers=auto leaves out the reduction of the allocation size
   (unsigned long)n * sizeof(int), at most 4000, but must not mark it
   __p2a_lowhalf_: the mark puts the size behind a temporary, where the
   transformation no longer reads n * sizeof(int) as n cells and computes
   the cells from the bytes converted to int instead, which wraps for a size
   past 2^31. */
#include <stdlib.h>
extern int __VERIFIER_nondet_int(void);
int main(void) {
    int n = __VERIFIER_nondet_int();
    if (n < 1) n = 1;
    if (n > 1000) n = 1000;
    int *a = malloc((unsigned long)n * sizeof(int));
    if (!a) return 0;
    a[n - 1] = 1;
    int r = a[n - 1] == 1 ? 0 : 1;
    free(a);
    return r;
}
