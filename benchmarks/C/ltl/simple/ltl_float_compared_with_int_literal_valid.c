/* A float variable compared with integer literals in the property and mixed with integer literals
   in the program.  C's usual arithmetic conversions make `0 < a`, `a <= 3`, `a / 2` and `a < 1`
   operations on floats, and the initialiser `= 3` and the assignment `a = 3` store the float 3.
   Read over the reals, a takes the values 3, 3/2, 3/4, 3, 3/2, ... and stays in (0, 3] for ever,
   so the property holds: `valid`.
   Two wrong readings this file tells apart: the property used to be refused (a real comparison
   applied to an integer literal), and reading `a / 2` as integer division makes a reach 0, which
   violates `0 < a`. */
//@ ltl invariant positive: [](AP(0 < a && a <= 3));

float a = 3;

int main() {
  while (1) {
    a = a / 2;
    if (a < 1) {
      a = 3;
    }
  }
  return 0;
}
