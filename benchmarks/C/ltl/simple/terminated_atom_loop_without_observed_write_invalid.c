// The loop changes nothing; it must still not count as termination (a suffix
// that writes no variable the property reads is otherwise replaced by the end
// of the run, which would make F(terminated) hold).
// expected: -p cltl invalid
//@ ltl invariant a: <>(AP(__terminated == 1));
int x = 0;
int main() { x = 1; while (1) { } return 0; }
