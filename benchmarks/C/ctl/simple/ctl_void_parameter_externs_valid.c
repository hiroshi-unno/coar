// External declarations in C's prototype form (void) declare the same functions as (); they used
// to be a syntax error.  x only decreases from 0, so x <= 0 on every path: valid.
extern void __VERIFIER_error(void);
extern void abort(void);
extern int __VERIFIER_nondet_int(void);
int x;
int __phi() { return CAG( CAP(x <= 0) ); }
void init() { x = 0; }
int body() {
  while(1) {
    x = x-1;
  }
}
int main() {}
