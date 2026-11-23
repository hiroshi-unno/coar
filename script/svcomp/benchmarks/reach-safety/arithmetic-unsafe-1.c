// Arithmetic reasoning test (UNSAFE)
// x * 1 == x, so reach_error is reachable for some x
extern void reach_error();
extern int input();

int main() {
  int x = input();
  int y = x * 1;

  if (y > 100) {
    reach_error(); // Reachable when x > 100 -> UNSAFE
  }

  return 0;
}
