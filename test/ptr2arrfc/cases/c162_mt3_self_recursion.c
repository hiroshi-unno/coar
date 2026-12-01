/* p2a-expect: memory-safety+nonterminating=79 memory-cleanup+nonterminating=80 */
/* A block is lost, then the program recurses without end: no loop is run, so
   only the entry of the function on the call graph's cycle, which keeps its
   MT3 check, is passed after the leak. A real run ends by exhausting the
   stack (the input's AddressSanitizer report is stack-overflow, the output
   gets SIGSEGV), so the differential run reports DIFF with the property
   unknown; the status a verifier reaches is the one stated above. */
#include <stdlib.h>
int rec(int n) {
    return rec(n + 1);
}
int main(void) {
    int *p = malloc(sizeof(int));
    p = 0;
    return rec(0);
}
