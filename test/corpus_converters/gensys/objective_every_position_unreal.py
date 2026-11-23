from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# The controller must step x from 0 to 1 and the environment steps it back: the guarantee x = 0 fails at every
# position after a controller move, which GenSys checks: UNREALIZABLE (realizable if only the controller's
# positions were read).

game_type = "Int"

def environment(x, x_):
    return x_ == x - 1

def move1(x, x_):
    return x_ == x + 1

controller_moves = [move1]

def init(x):
    return x == 0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return x == 0

    safety_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
