// Simple arithmetic test (SAFE)
// x + 1 > x always holds, so reach_error is unreachable
extern void reach_error();
extern int input();

int main() {
  int x = input();

  if (x + 1 <= x) {
    reach_error(); // Unreachable (no overflow) -> SAFE
  }

  return 0;
}
