from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# The controller can move only at x = 0, the initial state, and stays there: REALIZABLE.
# Every other state is a controller deadlock, so a translation that only assumes the initial region (and lets the
# game start anywhere) answers unrealizable.

game_type = "Int"

def environment(x, x_):
    return x_ == x

def move1(x, x_):
    return And(x == 0, x_ == x)

controller_moves = [move1]

def init(x):
    return x == 0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return x == 0

    safety_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
