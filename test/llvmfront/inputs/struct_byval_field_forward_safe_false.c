/* A struct passed by value from a field of another struct (a constant
   offset), and a struct parameter passed on by value to another function. */
extern void reach_error(void);
extern long __VERIFIER_nondet_long(void);
struct triple { long a; long b; long c; };
struct outer { int k; struct triple t; };
struct outer o;
static long last(struct triple t) { return t.c; }
static long forward(struct triple t) { return last(t) + t.a; }
int main(void) {
  long x = __VERIFIER_nondet_long();
  if (x < 0 || x > 1000) return 0;
  o.k = 5;
  o.t.a = x;
  o.t.b = 0;
  o.t.c = 2 * x;
  if (forward(o.t) == 3 * x) reach_error();
  return 0;
}
