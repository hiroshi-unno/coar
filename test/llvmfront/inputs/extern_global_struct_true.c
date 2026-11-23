extern void reach_error(void);
struct pair { int first; long second; };
extern struct pair outside;
int main(void) {
  long s = outside.second;
  outside.first = 1;
  if (outside.second != s) reach_error();
  return 0;
}
