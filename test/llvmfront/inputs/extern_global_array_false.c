extern void reach_error(void);
extern int outside[4];
int main(void) {
  outside[1] = 3;
  if (outside[2] == 9) reach_error();
  return 0;
}
