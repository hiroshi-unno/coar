/* The address model in a safety mode: a heap block whose only pointer is
   overwritten is lost (memtrack), in a program that also reaches another
   block through an integer. */
#include <stdlib.h>
struct node { long tag; struct node *next; };
int main(void) {
  struct node *a = malloc(sizeof(struct node));
  struct node *b = malloc(sizeof(struct node));
  if (!a || !b) return 0;
  a->tag = 1; a->next = b; b->tag = 2; b->next = 0;
  unsigned long t = (unsigned long)a;
  struct node **slot = (struct node **)(t + sizeof(long));
  if ((*slot)->tag != 2) return 1;
  *slot = 0;
  free(a);
  return 0;
}
