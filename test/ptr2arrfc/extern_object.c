/* An object the program declares and does not define (another translation
   unit would): its address is taken, so it lives in a region, as a static
   block whose cells start arbitrary.  Not linked, so not among the cases
   run differentially. */
struct module { int state; int refs; };
extern struct module __this_module;
extern int counter;
struct ops { struct module *owner; int n; };
struct ops o = { &__this_module, 3 };
int main(void) {
  int *c = &counter;
  *c = 5;
  o.owner->refs = 2;
  if (__this_module.refs != 2 || counter != 5) return 1;
  return o.n - 3;
}
