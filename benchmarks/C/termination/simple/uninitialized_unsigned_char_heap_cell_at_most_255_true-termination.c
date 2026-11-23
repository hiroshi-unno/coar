// An indeterminate unsigned char holds a value of its type (C11 6.2.6.1; termCOMP's rules: an uninitialised
// read returns a nondeterministic value), so the loop is never entered.
extern void *malloc(unsigned long);
int main(void) { unsigned char *p = malloc(1); if (*p > 255) { while (1) { } } return 0; }
