from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys ESEC/FSE 2021 form), not a GenSys benchmark.
# converter arguments: --flavour fse --param C=3
# FSE 2021 form: the environment adds 1 to x every round, so x <= C (C = 3, --param C=3) fails eventually from
# every state: no state wins, UNREALIZABLE.

C = sys.argv[1]

def environment(x, x_):
    return x_ == x + 1

def move1(x, x_):
    return x_ == x

controller_moves = [move1]

def guarantee(x):
    return x <= C

safety_fixedpoint(controller_moves, environment, guarantee, 0)
