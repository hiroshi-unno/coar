/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* The address of an external function whose parameter holds a function
   pointer, stored in a table that the program calls through only at
   other types (a driver's operations table of which one entry is used).
   No indirect call can reach the external function, so it never sees a
   function number. */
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
  return o->get(3) == 6 && o->show == dump ? 0 : 1;
}
