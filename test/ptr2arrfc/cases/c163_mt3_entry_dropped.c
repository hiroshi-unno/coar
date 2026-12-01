/* p2a-expect: memory-safety=timeout memory-cleanup=timeout memory-safety+nonterminating=79 memory-cleanup+nonterminating=80 */
/* A block is lost, then a loop calls a function without loops for ever: that
   function is on no cycle of the call graph, so MT3 places no check at its
   entry; the check at the head of the loop's body is
   passed after the leak. */
#include <stdlib.h>
int step(int x) {
    return x + 1;
}
int main(void) {
    int *p = malloc(sizeof(int));
    int i = 0;
    p = 0;
    while (1)
        i = step(i);
    return i;
}
