from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# The environment has no move unless x = 5.  GenSys counts an environment without a move as a controller win; the
# issy encoding cannot say so (issy refuses a game whose environment location may block), so the game must be
# refused rather than encoded with another meaning.

game_type = "Int"

def environment(x, x_):
    return And(x == 5, x_ == x)

def move1(x, x_):
    return x_ == x + 1

controller_moves = [move1]

def init(x):
    return x == 0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(x):
        return x <= 1

    safety_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
