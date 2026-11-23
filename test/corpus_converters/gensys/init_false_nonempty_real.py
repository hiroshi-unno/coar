from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# No initial region (init False): GenSys answers whether the winning region is non-empty.  The controller and
# the environment both keep x, so every x = 7 state wins: REALIZABLE (unrealizable if every state had to win).

game_type = "Int"

def environment(x, x_):
    return x_ == x

def move1(x, x_):
    return x_ == x

controller_moves = [move1]

def init(x):
    return False

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return x == 7

    safety_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
