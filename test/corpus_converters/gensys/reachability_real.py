from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# Reachability: the controller counts x up from 0 and the environment keeps it, so x = 3 is reached: REALIZABLE
# (unrealizable if read as the safety objective G x = 3).

game_type = "Int"

def environment(x, x_):
    return x_ == x

def move1(x, x_):
    return x_ == x + 1

controller_moves = [move1]

def init(x):
    return x == 0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return x == 3

    reachability_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
