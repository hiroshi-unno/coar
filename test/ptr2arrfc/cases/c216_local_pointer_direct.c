/* p2a-expect: normal=0 */
/* Local pointers to one local of their function, dereferenced directly
   (the variable then stays out of the regions): a scalar, a structure's
   fields through ->, an array's element at a constant index.  Left as
   pointers: one read as a value (a null test), one passed to a function,
   one with two targets, one to a local of an inner block. */
extern int __VERIFIER_nondet_int(void);
struct s { int a; int b[3]; };
static void set(int *q, int v) { *q = v; }
int main(void) {
  int x = 1;
  int *p = &x;
  *p = *p + 1;
  struct s v;
  struct s *q = &v;
  q->a = 2;
  q->b[1] = 3;
  int arr[4];
  int *r = &arr[2];
  *r = 5;
  int y = 0;
  int *t = &y;
  if (t) *t = 7;
  int z = 0;
  int *u = &z;
  set(u, 8);
  int w1 = 0, w2 = 0;
  int *m = __VERIFIER_nondet_int() ? &w1 : &w2;
  *m = 9;
  int k = 0;
  {
    int inner = 4;
    int *n = &inner;
    k = *n;
  }
  return (x == 2 && v.a == 2 && v.b[1] == 3 && arr[2] == 5 && y == 7 && z == 8
          && w1 + w2 == 9 && k == 4) ? 0 : 1;
}
