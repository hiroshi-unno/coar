from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# The controller has no move at the initial state x = 0 (its only move needs x = 1): it loses, UNREALIZABLE,
# although the guarantee is True.

game_type = "Int"

def environment(x, x_):
    return x_ == x

def move1(x, x_):
    return And(x == 1, x_ == x)

controller_moves = [move1]

def init(x):
    return x == 0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return True

    safety_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
