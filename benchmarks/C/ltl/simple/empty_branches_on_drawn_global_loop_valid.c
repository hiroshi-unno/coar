// A counted loop whose body branches on a global drawn at file scope and on a
// flag nothing else reads, each branch empty, followed by polling for ever.
// The two-way steps whose branches meet are removed before the translation,
// so neither the drawn global nor the flag becomes a variable of the loop's
// predicates; the property needs only the loop's termination (by count).
// expected: -p cltl valid
//@ ltl invariant positive: <>[]AP(polling == 1);
extern void __VERIFIER_assume(int);
extern int __VERIFIER_nondet_int();
int polling;
int powered;
int count;
int flag;
polling = __VERIFIER_nondet_int();
powered = __VERIFIER_nondet_int();
int main() {
  count = __VERIFIER_nondet_int();
  do {
    if (powered) { } else { }
    flag = 0;
    if (__VERIFIER_nondet_int()) { flag = 1; }
    if (flag) { } else { if (__VERIFIER_nondet_int()) { } }
    if (!powered) { }
    if (__VERIFIER_nondet_int()) { break; }
  } while (--count > 0);
  polling = 1;
  while (1) { }
}
