extern void reach_error(void);
extern int outside;
int main(void) {
  if (outside == 5) reach_error();
  return 0;
}
