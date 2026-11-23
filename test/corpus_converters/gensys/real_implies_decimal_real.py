from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# Real game with Implies and Decimal constants: the controller adds 0.25 below 0.5 and stays at 0.5, so x runs
# 0, 0.25, 0.5, 0.5, ... within x <= 0.5: REALIZABLE.  Implies read as And leaves no move at 0.5, and a constant
# misread (0.25 as 25) breaks the guarantee: both would answer unrealizable.

game_type = "Real"

def environment(x, x_):
    return x_ == x

def move1(x, x_):
    return And(Implies(x < 0.5, x_ == x + Decimal('0.25')), Implies(x >= 0.5, x_ == x))

controller_moves = [move1]

def init(x):
    return x == 0.0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return x <= Decimal('0.5')

    safety_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
