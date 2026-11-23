// Simple test for ReachSafety (SAFE)
extern void reach_error(void);

int main() {
  int x = 0;
  if (x != 0) {
    reach_error(); // unreachable
  }
  return 0;
}
