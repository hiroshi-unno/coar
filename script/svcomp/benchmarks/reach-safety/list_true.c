extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__noreturn__));
void reach_error() { __assert_fail("0", "t.c", 3, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern void *malloc(unsigned long);
/* Two list nodes on the heap; following the link reads the first node. */
struct node { int v; struct node *next; };
int main(void) {
  struct node *h = malloc(sizeof(struct node));
  h->v = 1;
  h->next = 0;
  struct node *n = malloc(sizeof(struct node));
  n->v = 2;
  n->next = h;
  if (n->next->v != 1) reach_error();
  if (n->next->next != 0) reach_error();
  return 0;
}
