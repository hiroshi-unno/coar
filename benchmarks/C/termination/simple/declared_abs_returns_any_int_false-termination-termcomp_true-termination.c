// termCOMP's rules: a function only declared returns a nondeterministic value of its return type, so
// abs(5) may be negative and the loop may run for ever (false-termination under that reading); under C11
// abs(5) is 5 (true-termination).
extern int abs(int);
int main(void) { int y = abs(5); while (y < 0) { } return 0; }
