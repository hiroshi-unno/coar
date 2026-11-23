/* The address model with the modelled library functions and the other
   ways a pointer is made: realloc, calloc, memcpy, memset, strlen, a
   string literal, a static initialiser, a local array, a number kept in a
   structure beside a pointer. */
#include <stdlib.h>
#include <string.h>
extern void abort(void);
struct node { struct node *next; void *tag; int v; };
int g = 5;
int *gp = &g;
unsigned long ga = (unsigned long)&g;
struct node head;
int main(void) {
  if ((unsigned long)gp != ga) abort();
  if (*(int *)ga != 5) abort();
  /* a number beside a pointer */
  head.tag = (void *)(long)77;
  head.next = &head;
  if ((long)head.tag != 77) abort();
  if ((unsigned long)head.next != (unsigned long)&head) abort();
  /* realloc keeps the cells and may move the block */
  int *a = malloc(2 * sizeof(int));
  if (!a) return 0;
  a[0] = 1; a[1] = 2;
  unsigned long before = (unsigned long)a;
  int *b = realloc(a, 4 * sizeof(int));
  if (!b) return 0;
  if (b[0] != 1 || b[1] != 2) abort();
  b[3] = 9;
  if (*(int *)((unsigned long)b) != 1) abort();
  (void)before;
  int *z = realloc((void *)0, sizeof(int));
  if (!z) return 0;
  *z = 4;
  if (*(int *)(unsigned long)z != 4) abort();
  /* calloc, memcpy, memset */
  struct node *n1 = calloc(1, sizeof(struct node));
  struct node *n2 = malloc(sizeof(struct node));
  if (!n1 || !n2) return 0;
  if (n1->next != 0 || n1->v != 0) abort();
  n1->next = &head; n1->v = 3; n1->tag = (void *)(unsigned long)n2;
  struct node *r = memcpy(n2, n1, sizeof(struct node));
  if (r != n2 || n2->next != &head || n2->v != 3) abort();
  if ((struct node *)n2->tag != n2) abort();
  r = memset(n2, 0, sizeof(struct node));
  if (r != n2 || n2->next != 0 || n2->tag != 0) abort();
  /* strings */
  char buf[8];
  char *s = strcpy(buf, "abc");
  if ((unsigned long)s != (unsigned long)buf) abort();
  if (strlen((char *)(unsigned long)buf) != 3) abort();
  const char *lit = "hello";
  unsigned long la = (unsigned long)lit;
  if (*(const char *)(la + 1) != 'e') abort();
  /* a local array, and the order of its elements' addresses */
  long arr[4];
  arr[2] = 6;
  unsigned long a0 = (unsigned long)arr, a2 = (unsigned long)&arr[2];
  if (a2 - a0 != 2 * sizeof(long)) abort();
  if (*(long *)a2 != 6) abort();
  if (!(arr < &arr[2]) || &arr[2] - arr != 2) abort();
  return 0;
}
