/* unsigned constants are still read through to_U in the unbounded reading;
   unreach-call, expected YES in every reading */
extern void reach_error(void);
extern unsigned __VERIFIER_nondet_uint(void);
int main(void) {
  unsigned u = 4294967295u;
  if (u != 4294967295u) reach_error();
  unsigned v = __VERIFIER_nondet_uint();
  if (v == 4294967295u && v < 10) reach_error();
  return 0;
}
