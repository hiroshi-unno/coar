from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys ESEC/FSE 2021 form), not a GenSys benchmark.
# converter arguments: --flavour fse --param C=5
# FSE 2021 form (Real variables, no initial region): REALIZABLE iff some state wins.  Both players keep x, so
# every x >= C wins (C = 5 from the command line, --param C=5): REALIZABLE.

C = sys.argv[1]

def environment(x, x_):
    return x_ == x

def move1(x, x_):
    return x_ == x

controller_moves = [move1]

def guarantee(x):
    return x >= C

safety_fixedpoint(controller_moves, environment, guarantee, 0)
