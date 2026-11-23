// abort() before p: the run ends there.  Read as the end of the run, the final
// state (x == 0) repeats for ever and x == 1 never comes; read as a cut path,
// there is no run at all and the property holds vacuously.
// expected: -p cltl invalid (abort ends the run and stutters, the default);
//           valid with temporal_semantics.abort_exit = Abort_no_run
//           (config/solver/muval_ultimate_ltl.json, config/solver/muval_tl_abort_no_run.json)
//@ ltl invariant a: <>(AP(x == 1));
extern void abort();
int x = 0;
int main() { abort(); x = 1; while (1) {} return 0; }
