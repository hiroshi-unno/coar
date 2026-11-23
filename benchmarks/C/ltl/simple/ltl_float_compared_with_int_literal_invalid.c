/* The twin of ltl_float_compared_with_int_literal_valid.c with a property that fails: a takes the
   values 3, 3/2, 3/4, ..., and 3/4 > 1 is false, so `invalid`.  It pins the direction a conversion
   of the integer literal must not over-shoot into (a comparison made vacuous, or the literal read
   as some other value). */
//@ ltl invariant positive: [](AP(a > 1));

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
