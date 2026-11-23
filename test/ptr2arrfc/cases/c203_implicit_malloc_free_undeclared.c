/* Expected: transformed. malloc and free are called and never declared (no
   #include <stdlib.h>). GCC and Clang read the calls with the builtins'
   types (void *malloc(size_t), void free(void *)), with a warning; C90's
   implicit declaration would make malloc return int and the cast below an
   integer-to-pointer cast. The pass declares both with the builtins' types
   before main, so the program is read as the compilers read it. */
typedef struct node { int h; struct node *next; } Node;
int main(void) {
  Node *n = (Node *)malloc(sizeof(Node));
  n->h = 1;
  n->next = 0;
  int r = n->h;
  free(n);
  return r - 1;
}
