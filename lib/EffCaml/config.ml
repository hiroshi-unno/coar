(* Configuration of EffCaml: whether to trace, the higher-order model
   checker ([HOMCSolver]) its generated problems and a HORS problem given to
   it are handed to, and, under [ehmtt], how an EHMTT program's generated
   problems are checked and kept, whichever checker [solver] names (no other
   configuration carries these options). *)

open Core
open Common.Util

(* which CPS transformation produces the model-checking problems: [Legacy] is
   the generator of [Cgen] (Sekiyama and Unno's OOPSLA 2024 transformation
   with a coercion for recursive calls under a handler); [Selective_atp]
   asks the CPS framework for the selective transformation of Sekiyama, Dal
   Lago and Unno (OOPSLA 2025), followed by a call-by-value CPS into the
   recursion scheme, with each operation's kind read from its performs (ATP
   iff every perform of it is [perform_atp]) *)
type cps_scheme = Legacy | Selective_atp [@@deriving yojson]

type t = {
  verbose : bool; [@default false]
  cps_scheme : cps_scheme; [@default Legacy]
  cps_coerce_branches : bool; [@default true]
      (** under [Selective_atp]: coerce a branch of [if] whose computation
          type differs from the [if]'s to it, by the subtyping coercion of
          the selective transformation (an answer-modifying handler around an
          [if] with a pure branch otherwise gives an ill-sorted scheme, which
          the route refuses with [unknown]).  On by default: a coercion only
          adds an adapter where the scheme would otherwise be refused as
          ill-sorted, and on the in-house effect corpus it turned refusals
          into the labelled answers and changed no other verdict *)
  cps_answer_coercion : bool; [@default true]
      (** under [Selective_atp]: where a handling construct's answer is used
          at a larger type than its own (a state-passing handler's answer
          function, which performs nothing, applied where the enclosing
          function's operations may be performed), and where a clause body
          returns at a larger answer type than its own, the value is wrapped
          by the paper's subtyping coercion; off, neither is coerced.  On by
          default, for the reason given for [cps_coerce_branches]; the two
          are complementary (a handler whose clauses answer at different
          types around an [if] needs both) *)
  cps_narrow_rec_sig : bool; [@default true]
      (** under [Selective_atp]: a recursive function whose latent signature
          is larger than the operations that escape its body (one called
          inside a handled computation of its own body, whose signature the
          analysis bounds from above by the handled one's) is translated at
          the smaller signature, its uses restricting their handlers to it;
          off, at the analysis's signature.  On by default: on the in-house
          effect corpus it acted only on two state-passing programs, which it
          let answer their labels, and changed no other verdict; a slot of
          the dropped operations is filled by a failing handler that the
          narrowing claims is never applied, so an [unsat] answer on a
          narrowed program rests on that claim *)
  solver : HOMCSolver.Config.t ext_file;
      [@default Common.Util.ExtFile.Filename "./config/solver/horsat2_ce.json"]
  ehmtt : HOMC.EhmttOptions.t; [@default HOMC.EhmttOptions.default]
  ltl_solver : string; [@default "./config/solver/muval.json"]
      (** the solver configuration (MuVal, or the printer) that a file with a
          [check_ltl] attribute is answered with: such a file goes through the
          CPS framework's order-1 route to a muCLP problem, never to the
          higher-order model checker *)
  mbcsol : RCaml.MBcsol.Config.t;
      [@default
        Common.Util.config_default RCaml.MBcsol.Config.of_yojson
          {|{"last_resort":["Forced_shape"]}|}]
      (** the effect-constraint solver's settings (the solver is shared with
          RCaml); its [verbose] is replaced by this configuration's.  EffCaml's
          default differs from the solver's own in [last_resort]: here
          [Forced_shape], which ends in the same solution wherever [Guess]
          does and differs only where [Guess] would assign what no solution
          has; RCaml keeps the solver's default [Guess] because its corpus has
          not been measured under [Forced_shape].  A configuration that writes
          an [mbcsol] object gets the solver's defaults for the fields the
          object omits, so one that sets any field here must also write
          [last_resort] to keep [Forced_shape] *)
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
  let name = "EffCaml"
  let instantiate = instantiate_ext_files
end)
