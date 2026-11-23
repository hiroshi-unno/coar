/* p2a-expect: assume-safety=0 */
/* Expected: refused in the normal mode, transformed with --assume-safety.
   p and q point into different objects, which the rewriting places in
   different regions, so their ordered comparison is undefined (C11
   6.5.8p5). The normal mode refuses it; with --assume-safety an execution
   that evaluates it ends there, as at any other undefined access, with
   status 0. The input's own value of the comparison does not change its
   status. */
int main(void) {
  int a[2], b[2];
  int *p = a, *q = b;
  int x;
  if (p < q) x = 1; else x = 2;
  a[0] = x;
  return 0;
}
