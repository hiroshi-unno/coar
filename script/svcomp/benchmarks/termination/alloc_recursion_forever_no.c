extern void abort(void);
extern void *malloc(unsigned long);
/* A recursion that allocates a block at every call and never returns.  Every
   execution is infinite, so the program does not terminate; a translation in
   which the allocator itself ends an execution after many allocations (a
   counter of blocks that overflows, or a table of blocks with a bounded
   length) makes it look terminating. */
struct node { int val; struct node *next; };
struct node *build(int n) {
  struct node *p = malloc(sizeof(struct node));
  if (p == 0)
    abort();
  p->val = n;
  p->next = build(n);
  return p;
}
int main(void) {
  build(0);
  return 0;
}
