# Probability of an LTL property on a PRISM DTMC, by Storm (stormpy).
#   python -I ltl_prob.py MODEL.prism 'P=? [ ... ]'
# Prints the value at the initial state as a decimal, or "ERROR <message>".
import sys

import stormpy


def main():
    model_file, prop = sys.argv[1], sys.argv[2]
    try:
        prog = stormpy.parse_prism_program(model_file)
        props = stormpy.parse_properties(prop, prog)
        model = stormpy.build_model(prog, props)
        result = stormpy.model_checking(model, props[0])
        print(repr(float(result.get_value(model.initial_states[0]))))
    except Exception as e:  # report, the caller decides
        print("ERROR " + str(e).replace("\n", " "))


main()
