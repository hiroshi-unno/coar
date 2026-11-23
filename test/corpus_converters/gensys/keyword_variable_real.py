from gensys.helper import *
from gensys.fixpoints import *
from z3 import *

# A hand-written known-answer game for script/gensys_to_issy.py (GenSys-LTL form), not a GenSys benchmark.
# converter arguments: --flavour ltl
# The state variable is named ok, an issy keyword (and the name of the translation's winning sink), so the
# translation renames it.  The controller moves ok from 0 to 1 and the environment keeps it: the guarantee
# ok <= 1 holds at every position, REALIZABLE.

game_type = "Int"

def environment(ok, ok_):
    return ok_ == ok

def move1(ok, ok_):
    return And(ok == 0, ok_ == 1)

def move2(ok, ok_):
    return And(ok == 1, ok_ == ok)

controller_moves = [move1, move2]

def init(ok):
    return ok == 0

spec_type = sys.argv[1]

if spec_type == "simple":

    def guarantee(ok):
        return ok <= 1

    safety_fixedpoint_gensys(controller_moves, environment, guarantee, 0, game_type, init)
