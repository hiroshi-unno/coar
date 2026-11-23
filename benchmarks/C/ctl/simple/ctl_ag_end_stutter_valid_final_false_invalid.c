// body() returns at once, with x == 0.  AG(x == 0): the final state repeats
// for ever and satisfies it (the default, and also with no successor after
// the end); with every modality false at a final state (no G holds at the end
// of a finite trace), AG fails.
// expected: -p cctl valid (a terminating run stutters, the default);
//           invalid with temporal_semantics.terminating = Final_state_false
//           (config/solver/muval_tl_final_state_false.json)
int x;
int __phi() { return CAG( CAP(x == 0) ); }
void init() { x = 0; }
int body() { return 0; }
int main() {}
