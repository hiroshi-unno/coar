// Conditional test (UNSAFE)
// One branch reaches error
extern void reach_error();
extern int input();

int main() {
  int x = input();

  if (x > 50) {
    reach_error(); // Reachable when x > 50 -> UNSAFE
  }

  return 0;
}
