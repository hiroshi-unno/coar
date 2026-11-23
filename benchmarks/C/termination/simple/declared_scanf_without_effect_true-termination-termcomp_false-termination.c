// termCOMP's rules: a function only declared has no side effects, so scanf leaves x at 0 and main terminates
// (true-termination under that reading); under C11 scanf may store a nonzero value (false-termination).
extern int scanf(const char *, ...);
int main(void) { int x = 0; scanf("%d", &x); while (x != 0) { } return 0; }
