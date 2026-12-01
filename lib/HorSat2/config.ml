(* Configuration of the HorSat2 wrapper: each Boolean field switches on the
   command-line flag of the same name ([-noce]: no counterexample is printed,
   [-merge], [-gfp]) of the external [horsat2] executable.  [-gfp] is not in
   HorSat2's documentation, only in its source (version 0.95), where it sets
   [Flags.negate_automaton := false]; no other line of that source reads the
   flag, so the switch changes nothing in that version.

   [lazy_]: [true] passes [-lazy], which in HorSat2 0.95 only sets
   [Flags.eager := false].  Its sole readers are the tests for a rule with no
   head variable (no parameter applied to an argument) in [saturate.ml]
   ([has_noheadvar]) and [ai.ml] ([mk_binding_depgraph_for_nt]): eagerly, such
   a rule is typed without a variable environment, by enumerating every type
   environment its body admits (a product over its subterms); lazily, it is
   typed like every other rule, under the argument bindings the flow analysis
   finds reaching it.  Both modes decide the same property of the same
   scheme (assumed from HorSat2's design, not proved here, and not checked at
   run time), so the field changes the model checker's work and never the
   question; the output it prints, which the wrapper reads positionally, has the
   same shape in both modes.  [false] (the default) leaves HorSat2's own
   default, eager, in place.  The field is spelled [lazy] in JSON; [lazy] is
   an OCaml keyword. *)
open Core
open Common.Util

type t = { verbose : bool; [@default false] noce : bool; [@default true] merge : bool; [@default false] gfp : bool; [@default false]
  lazy_ : bool [@key "lazy"] [@default false] }
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg = Ok cfg

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "HorSat2"
  let instantiate = instantiate_ext_files
end)
