/* Expected: refused (exit status 2). The bytes of a long double read
   through an unsigned char pointer make its region a byte region, and a
   long double has no encoding the output reads bytes through (eighty bits
   of value followed by padding). */
int main(void) {
    long double d = 1.0L;
    unsigned char *p = (unsigned char *)&d;
    return p[9] == 0x3f ? 0 : 1;
}
