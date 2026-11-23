// An indeterminate signed char holds a value of its type, at least -128, so the loop is never entered.
extern void *malloc(unsigned long);
int main(void) { signed char *p = malloc(1); if (*p < -128) { while (1) { } } return 0; }
