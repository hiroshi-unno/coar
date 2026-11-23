(* cvc5 asked for a validity proof as a separate process.  The mechanism (the
   text adjustments for cvc5's reading, the budget and the wall-clock kill, the
   optional record, the memo of definite answers, the confirmer registered with
   the Z3 interface) is [Cvc5.Cvc5Validity]'s, shared with the rest of CoAR's
   cvc5 back end; this module re-exports it under the name the PCSat callers
   use, with every value, reference and counter the same one. *)
include Cvc5.Cvc5Validity
