/* A struct passed by value from an element of an array at a variable index
   (clang passes the element's address as a byval argument). */
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
struct triple { long a; long b; long c; };
struct triple table[4];
static long sum(struct triple t) { return t.a + t.b + t.c; }
int main(void) {
  int i = __VERIFIER_nondet_int();
  if (i < 0 || i >= 4) return 0;
  table[i].a = 1;
  table[i].b = 2;
  table[i].c = 3;
  if (sum(table[i]) != 6) reach_error();
  return 0;
}
