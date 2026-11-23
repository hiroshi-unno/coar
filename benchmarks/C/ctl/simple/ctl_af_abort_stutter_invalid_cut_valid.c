// abort() at once, with x == 0.  AF(x == 1): abort ends the run, whose final
// state repeats for ever, so x == 1 never comes (the default); read as a cut
// path, no path leaves the state and AF holds vacuously.
// expected: -p cctl invalid (abort ends the run and stutters, the default);
//           valid with temporal_semantics.abort_exit = Abort_no_run
//           (config/solver/muval_tl_abort_no_run.json)
extern void abort();
int x;
int __phi() { return CAF( CAP(x == 1) ); }
void init() { x = 0; }
int body() { abort(); x = 1; while (1) { } }
int main() {}
