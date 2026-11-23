from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# Buechi: the controller toggles x between 0 and 1 and the environment keeps it, so x = 1 holds infinitely often:
# REALIZABLE (unrealizable read as G x = 1 or as co-Buechi FG x = 1).

game_type = "Int"

def environment(x, x_):
    return x_ == x

def move1(x, x_):
    return x_ == 1 - x

controller_moves = [move1]

def init(x):
    return x == 0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return x == 1

    buchi_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
