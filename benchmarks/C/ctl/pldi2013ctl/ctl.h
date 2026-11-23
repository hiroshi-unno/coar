#ifndef __CTL_H
#define __CTL_H

int dummy;
int ASSUME;
int rv_init;
unsigned int _NONDET;
unsigned int _SUBCALLS;
unsigned int _SUBRETS;
#define assume(e) ASSUME = e;
#define nondet() _NONDET;
#define DOCHECK() (check = 1)

int COR(int a, int b) { return 1; }
int CAND(int a, int b) { return 1; }
int CIMP(int a, int b) { return 1; }
int CAF(int a) { return 1; }
int CAG(int a) { return 1; }
int CEF(int a) { return 1; }
int CEG(int a) { return 1; }
int CAP(int a) { return 1; }

#endif
