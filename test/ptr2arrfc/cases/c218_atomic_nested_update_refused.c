/* Expected: refused (exit status 2), kind atomic-update.  An increment of
   an atomic object inside a larger expression: one atomic step whose result
   the expression goes on to use, which cannot be bracketed as a statement
   of its own. */
_Atomic int n;
int a[4];
int main(void) { a[n++] = 1; return a[0] == 1 ? 0 : 1; }
