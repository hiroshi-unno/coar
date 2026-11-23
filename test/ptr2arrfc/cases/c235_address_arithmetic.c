/* The address model: a member is reached by adding its offset to the
   structure's address held in an integer (the form old CIL output has).
   The region is one of bytes, laid out as in the input, and its blocks
   are aligned. */
#include <stdlib.h>
#include <stddef.h>
extern void abort(void);
struct in { int k; char *name; };
struct s { long a; int b; int c; char d[8]; struct in *link; struct in emb; };
int main(void) {
  struct s *p = malloc(sizeof(struct s));
  struct in other;
  if (!p) return 0;
  p->a = 5; p->b = 6; p->c = 7; p->d[3] = 9; p->link = &other; p->emb.k = 11;
  other.k = 21;
  unsigned long t = (unsigned long)p;
  unsigned long u = t + offsetof(struct s, b);
  int *ib = (int *)u;
  if (*ib != 6) abort();
  *((int *)(t + offsetof(struct s, c))) = 70;
  if (p->c != 70) abort();
  char *c = (char *)(t + offsetof(struct s, d) + 3);
  if (*c != 9) abort();
  struct in **lk = (struct in **)(t + offsetof(struct s, link));
  if ((*lk)->k != 21) abort();
  struct in *em = (struct in *)(t + offsetof(struct s, emb));
  if (em->k != 11) abort();
  /* back from a member to its structure */
  struct s *back = (struct s *)((unsigned long)em - offsetof(struct s, emb));
  if (back != p || back->a != 5) abort();
  if ((t & 15UL) != 0) abort();
  int x = 3;
  unsigned long ax = (unsigned long)&x;
  *(int *)ax = 4;
  if (x != 4) abort();
  if (ax % sizeof(int) != 0) abort();
  char *m = malloc(3);
  char *n = malloc(5);
  if (!m || !n) return 0;
  if (((unsigned long)m & 7UL) != 0 || ((unsigned long)n & 7UL) != 0) abort();
  if ((unsigned long)m == (unsigned long)n) abort();
  return 0;
}
