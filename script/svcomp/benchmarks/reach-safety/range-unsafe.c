// Range test (UNSAFE)
// x can be in range [0, 100], so error is reachable
extern void reach_error();
extern int input();

int main() {
  int x = input();

  if (x >= 0 && x <= 100) {
    if (x == 50) {
      reach_error(); // Reachable when x = 50 -> UNSAFE
    }
  }

  return 0;
}
