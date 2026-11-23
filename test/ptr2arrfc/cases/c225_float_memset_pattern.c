/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* memset with a byte other than 0 on blocks of doubles and floats in typed
   regions: each cell gets the value whose encoding is the pattern (0x40
   repeated is 2.0039215087890625 as a double, 0xff a NaN). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
    double *d = malloc(4 * sizeof(double));
    float *f = malloc(4 * sizeof(float));
    if (!d || !f) return 0;
    memset(d, 0x40, 4 * sizeof(double));
    memset(f, 0x3f, 4 * sizeof(float));
    printf("%a %a\n", d[3], (double)f[2]);
    memset(d, 0xff, 2 * sizeof(double));
    printf("%d %a\n", d[0] != d[0], d[2]);
    free(d);
    free(f);
    return 0;
}
