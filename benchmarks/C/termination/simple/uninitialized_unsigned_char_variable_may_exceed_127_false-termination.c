// An indeterminate unsigned char variable may hold any value of [0, 255], 200 among them, so the loop may be
// entered (a draw from the signed range [-128, 127] would never enter it).
int main(void) { unsigned char c; if (c > 200) { while (1) { } } return 0; }
