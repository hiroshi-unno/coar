#include <stdio.h>
extern int __VERIFIER_nondet_int(void);
void printLine(const char *line)
{
  if (line != 0) printf("%s\n", line);
}
int main(void)
{
  int buffer[10] = {0};
  int data = __VERIFIER_nondet_int();
  printLine("start");
  if (data >= 0) {
    buffer[data] = 1;
  }
  return 0;
}
