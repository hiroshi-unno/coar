// Conditional test (SAFE)
// Both branches avoid reach_error
extern void reach_error();
extern int input();

int main() {
  int x = input();

  if (x > 0) {
    if (x < 0) {
      reach_error(); // Unreachable: x > 0 and x < 0 contradiction
    }
  } else {
    if (x > 0) {
      reach_error(); // Unreachable: x <= 0 and x > 0 contradiction
    }
  }

  return 0;
}
