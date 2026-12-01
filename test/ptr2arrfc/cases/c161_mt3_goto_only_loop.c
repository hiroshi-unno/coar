/* p2a-expect: memory-safety=timeout memory-cleanup=timeout memory-safety+nonterminating=79 memory-cleanup+nonterminating=80 */
/* A block is lost inside a loop made only of a backward goto, after the
   function's entry: CIL makes no Loop of it, so the check MT3 places before
   the goto's target is the one an execution that does not halt passes after
   the leak (with checks at the function entries only, this leak was missed). */
#include <stdlib.h>
int main(void) {
    int *p = 0;
    int n = 0;
again:
    if (n == 1)
        p = 0;
    else
        p = malloc(sizeof(int));
    n = 1;
    goto again;
    return 0;
}
