/* The unreach-call error function defined with C99 inline and no other
   declaration, as the neural-networks tasks write it.  The front end keeps it
   as a static copy named reach_error__fc_inline; the output must define and
   call reach_error itself, which is how the verifiers downstream recognise
   the error.  Kept out of tests/cases: compiled as it is, the input calls an
   external reach_error (an inline definition provides none), so a
   differential run would compare the environment's reach_error with this
   body. */
extern void abort(void);
extern int __VERIFIER_nondet_int(void);
inline void reach_error() { abort(); }
int main(void) {
  int x = __VERIFIER_nondet_int();
  if (x == 3) reach_error();
  return 0;
}
