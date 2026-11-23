// init() leaves x unconstrained; it never changes.  AG(x > 0) holds from the
// initial states with x > 0 and from no other.
// expected: -p cctl invalid (every initial state, the default);
//           valid with temporal_semantics.initial_quantifier = Some_initial_state
//           (config/solver/muval_tl_some_initial_state.json)
int x;
int __phi() { return CAG( CAP(x > 0) ); }
void init() { }
int body() { while (1) { } }
int main() {}
