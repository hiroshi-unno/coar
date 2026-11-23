/* Expected: refused (exit status 2), kind function-pointer-external.  As
   c263, but the program calls the entry: the external function would
   receive the table and could call through it. */
struct ops;
extern void dump(struct ops *o, unsigned i);
struct ops {
  int (*get)(int);
  void (*show)(struct ops *, unsigned);
};
static int twice(int x) { return 2 * x; }
static struct ops table = { .get = twice, .show = dump };
int main(void) {
  struct ops *o = &table;
  o->show(o, 1);
  return o->get(3) == 6 ? 0 : 1;
}
