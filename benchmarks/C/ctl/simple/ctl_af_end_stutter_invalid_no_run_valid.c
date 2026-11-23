// body() returns at once, with x == 0.  AF(x == 1) at the end of the run: the
// final state repeats for ever, so x == 1 never comes (the default); with no
// successor after the end, every path from there is no path and AF holds
// vacuously; with every modality false at a final state, AF needs x == 1 by
// the end.
// expected: -p cctl invalid (a terminating run stutters, the default);
//           valid with temporal_semantics.terminating = No_run
//           (config/solver/muval_tl_terminating_no_run.json);
//           invalid with temporal_semantics.terminating = Final_state_false
int x;
int __phi() { return CAF( CAP(x == 1) ); }
void init() { x = 0; }
int body() { return 0; }
int main() {}
