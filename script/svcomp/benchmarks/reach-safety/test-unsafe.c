// Simple test for ReachSafety (UNSAFE)
extern void reach_error(void);

int main() {
  int x = 1;
  if (x != 0) {
    reach_error(); // reachable -> UNSAFE
  }
  return 0;
}
