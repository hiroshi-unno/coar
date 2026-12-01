(* Configuration of the Printer backend, which dumps a problem in another
   format instead of solving it: the preprocessor run first, and the output
   format chosen per input class (SAT problems as text or as a higher-order
   model-checking problem, SMT as text or SMT-LIB2, labelled transition
   systems as muCLP or as a predicate constraint problem). *)
open Core
open Common.Util
open Preprocessing

type sat_format = String | HOMC [@@deriving yojson]
type smt_format = String | SMT2 [@@deriving yojson]
(* [QFL noise]: a transition system with a Buechi condition as a probabilistic
   QFL problem, with the noise [QFL.LtsProb] describes *)
type lts_format = MuCLP | PCSP | QFL of QFL.LtsProb.noise [@@deriving yojson]

(* how a muCLP query is printed: as itself ([MuCLP], the [.hes] format, or
   [Fix_smt2], the SMT-LIB2 form with [mu]/[nu] markers that [-p muclp] reads
   from a [.smt2] file); as the predicate constraint problem MuVal's
   reduction gives its primal or its dual side (the problem MuVal solves,
   [MuVal.Solver.pfwcsp_of_query]); or, for a query of one fixpoint kind, as
   an ECHC or a UCHC system ([MuCLP.ToChc]), refused with its reason outside
   the syntax those readers take *)
type muclp_format = MuCLP | Fix_smt2 | PfwCSP_primal | PfwCSP_dual | ECHC | UCHC
[@@deriving yojson]

(* how a predicate constraint problem is printed: as clauses ([Clauses], in
   [smt_format]); or, for an SMT-LIB input that is a universally quantified
   Horn system, as the muCLP problem of [MuCLP.OfUchc], whose query is valid
   iff the system is satisfiable ([Uchc_as_muclp]; read from the assertions as
   written, so a [.clp] input is refused).  The constructor names differ from
   [lts_format]'s and [muclp_format]'s so that no constructor is ambiguous. *)
type pcsp_format = Clauses | Uchc_as_muclp [@@deriving yojson]

type t = {
  frontend : Common.FrontendConfig.t; [@default Common.FrontendConfig.default]
      (** how the input is read before this backend solves it (T2 blocks,
          C nondeterministic values, the [?Omega], [ltsrel], BTOR2 witness
          and LLVM IR frontends); the driver reads it, the solver does not *)
  preprocessor : Preprocessor.Config.t ext_file; [@default Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/disable.json"]
      (** the preprocessor run on a predicate constraint problem before it is
          printed.  Off by default, so that the printed problem is the one
          read (or generated), not the one a solver works on after its own
          simplification: a printed file is input to other tools and to
          later runs, and a preprocessed one had already lost what the
          preprocessor decided (eliminated predicates, dropped arguments) and
          could answer differently from its source when the preprocessing
          refutes on its own.  [printer_pp.json] and [printer_smt2_pp.json]
          print the solver's view (the default preprocessor). *)
  homc_sat : HOMCSat.Config.t; [@default Common.Util.config_default HOMCSat.Config.of_yojson "{}"]
  sat_format : sat_format; [@default HOMC]
  smt_format : smt_format; [@default SMT2]
  t2_integers : Ast.IntegerReading.t; [@default Ast.IntegerReading.Mathematical]
      (** how a T2 file's integer variables and arithmetic are read
          ([-p ltssafe], [ltsnsafe], [ltsterm], [ltsnterm], [ltsbuchi],
          [ltsexbuchi], [ltsterminter]): [Mathematical] as integers with no
          wrap-around, [Bit_vector d] as bit-vectors of the width a [TYPE]
          line states and of [d.default_width] (signedness
          [d.default_signed]) where it states none; in JSON [["Bit_vector",
          {}]] for 32 bits, signed.  Read by the reader, before any solving *)
  lts_format : lts_format; [@default MuCLP]
  muclp_format : muclp_format; [@default MuCLP]
  pcsp_format : pcsp_format; [@default Clauses]
  muval_config : string; [@default "./config/solver/muval.json"]
      (** the MuVal configuration whose reduction [PfwCSP_primal] and
          [PfwCSP_dual] print (its optimiser, its existential elimination and
          its reduction switches decide the problem) *)
  add_missing_forall : bool; [@default false]
  simplify_inline_lets_once : bool; [@default true]
      (** see [Ast.Evaluator.simplify_inline_lets_once]; on by default, as the
          simplifier's own default; process-wide, set from this value when the
          printer is built *)
  simplify_skip_settled_bv_eval : bool; [@default false]
      (** see [Ast.Evaluator.simplify_skip_settled_bv_eval]; process-wide once
          on, set when the printer is built *)
  hfl_format : string; [@default "coar"]
      (** how an HFL problem is printed: as an HES in a dialect (["coar"],
          ["rethfl"], ["hflmc2"], ["muhfl"]), as its OCaml representation in
          RCaml's Boolean HFL mode (["ocaml"]), or, at order 1, as a muCLP
          (["muclp"]) *)
}
[@@deriving yojson]

module type ConfigType = sig
  val config : t
end

let instantiate_ext_files cfg =
  let open Or_error in
  Preprocessor.Config.load_ext_file cfg.preprocessor >>= fun preprocessor ->
  HOMCSat.Config.instantiate_ext_files cfg.homc_sat >>= fun homc_sat ->
  Ok { cfg with preprocessor; homc_sat }

include MakeExtFile (struct
  type nonrec t = t

  let of_yojson = of_yojson
  let to_yojson = to_yojson
  let name = "Printer"
  let instantiate = instantiate_ext_files
end)
