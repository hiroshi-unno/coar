(* Configuration of HOMCSat, the solver for SAT, DQSAT and higher-order
   Boolean satisfiability problems that reduces them to higher-order model
   checking: the model checker to use, and whether implication, equivalence
   and exclusive or are rewritten into negation, conjunction and disjunction
   before translation instead of being kept as terminals of their own, and
   how a quantified function is passed between the generated rules. *)
open Core
open Common.Util

type t = {
  verbose : bool; [@default false]
  solver : HOMCSolver.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/solver/horsat2.json"]
  encode_bool_ops : bool; [@default false]
  quantified_function_as_parameter : bool; [@default true]
      (* how a variable bound by a quantifier over a function sort is passed
         to the rules generated below its binder: [false] as the Boolean
         digits that determine it, [true] as one function parameter, chosen
         by a chain of partial applications of [Flat<s>] to Boolean
         constants; both denote the same disjunction (conjunction) over the
         sort, and only the model checker's work differs.  [true] is the
         default because HorSat2 types a rule without a variable environment
         by a product over its arguments' types, which is exponential in the
         number of digit parameters: two quantified [bool -> bool -> bool]
         functions (eight digits) exhaust 6 GB where the two parameters
         answer in a few seconds, and on every input measured the parameter
         form gave the same verdict, at a cost of about one second at most
         on inputs both forms decide *)
  free_parameters_identity_head : bool; [@default true]
      (* [true]: after either representation, every rule generated for a
         subformula or a quantifier chain loses the parameters its tree does
         not depend on, and one that then applies none of its parameters gets
         an identity parameter applied to its body; both keep the generated
         tree, and only the model checker's work differs.  [true] is the
         default because a parameter the body never reads still enters
         HorSat2's product over the rule's argument types: on the closure
         inputs that ask for a unique relation that product exhausts 6 GB,
         and without the unread parameters they answer in about two seconds;
         no input measured changed its verdict, and the largest slowdown seen
         was from about 2.5 s to about 10 s on an input both settings decide *)
}
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg =
  let open Or_error in
  HOMCSolver.Config.load_ext_file cfg.solver >>= fun solver ->
  Ok { cfg with solver }

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "HOMCSat"
  let instantiate = instantiate_ext_files
end)
