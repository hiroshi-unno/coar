open Core
open Common.Util
open Preprocessing

module type SolverType = sig
  val print_sat : SAT.Problem.t -> unit
  val print_dqsat : DQSAT.Problem.t -> unit
  val print_hosat : HOSAT.Problem.t -> unit
  val print_homc : HOMC.Problem.t -> unit
  val print_smt : SMT.Problem.t -> unit

  (*val string_of_pcsp : PCSP.Problem.t -> string*)
  val print_pcsp : PCSP.Problem.t -> unit Or_error.t
  val print_muclp : MuCLP.Problem.t -> unit
  val print_lts : LTS.Problem.t -> unit
  val print_xmltype : Grammar.RegTreeExpReader.defs -> unit

  val print_hfl : string -> unit Or_error.t
  (** an HES or its OCaml representation, by file name, printed in the
      configured [hfl_format] *)

  val print_qfl : ?header:string -> QFL.Problem.t list -> unit Or_error.t
  (** QFL problems in the concrete syntax of [-p qfl] ([.qhes]), as one text
      that reads back as the same problems in the same order (several queries
      of one system of equations, [QFL.Qhes.str_of_list]); [header] is printed
      first as a comment *)
end

(* A muCLP equation of kind [MuOrNu] has no concrete syntax: printed as it is
   ([=mu_or_nu]), the file is refused by the reader of the format.  Its
   producer guarantees that the least and the greatest reading give the same
   solution, so either keyword states the same problem; [mu] is written when no
   equation is a greatest fixpoint, so that a problem of least fixpoints only
   (a termination problem from an LTS) reads back as one, and [nu] otherwise,
   the reading the reductions give it.  Every other equation is unchanged. *)
let with_concrete_fixpoints (muclp : MuCLP.Problem.t) =
  let open Ast.LogicOld in
  let kind =
    if
      List.exists muclp.preds ~f:(fun (p : MuCLP.Pred.t) ->
          Poly.(p.kind = Predicate.Nu))
    then Predicate.Nu
    else Predicate.Mu
  in
  {
    muclp with
    preds =
      List.map muclp.preds ~f:(fun (p : MuCLP.Pred.t) ->
          if Poly.(p.kind = Predicate.MuOrNu) then { p with kind } else p);
  }

(* The problem as the [.hes] format prints it so that its reader reads it
   back: concrete fixpoint keywords, and every name the reader would take for
   other tokens (a transition system's [x.0], [bb1.i], [x!1]) renamed to one
   it reads, injectively and deterministically ([MuCLP.Util.readable_names]). *)
let printable_muclp muclp =
  MuCLP.Util.readable_names @@ with_concrete_fixpoints muclp

module Make (Config : Config.ConfigType) : SolverType = struct
  let config = Config.config

  let () =
    Atomic.set Ast.Evaluator.simplify_inline_lets_once
      config.simplify_inline_lets_once

  let with_bv_eval_policy f =
    Ast.Evaluator.with_skip_settled_bv_eval
      config.simplify_skip_settled_bv_eval f

  let preprocessor =
    let open Or_error in
    ExtFile.unwrap config.preprocessor >>= fun cfg -> Ok (Preprocessor.make cfg)

  (*let string_of_pcsp pcsp =
    match config.smt_format with
    | SMT2 ->
        Smtlib2.of_pcsp ~id:None (*ToDo*)
          ~add_missing_forall:config.add_missing_forall pcsp
    | String -> PCSP.Problem.str_of pcsp*)

  let print_homc = HOMC.Problem.pr Format.std_formatter

  let print_sat cnf =
    match config.sat_format with
    | HOMC ->
        let module HOMCSat = HOMCSat.Solver.Make (struct
          let config = config.homc_sat
        end) in
        print_homc @@ HOMCSat.homc_of_hosat @@ HOSAT.Problem.of_sat cnf
    | String -> print_endline @@ SAT.Problem.str_of cnf

  let print_dqsat dqsat =
    match config.sat_format with
    | HOMC ->
        let module HOMCSat = HOMCSat.Solver.Make (struct
          let config = config.homc_sat
        end) in
        print_homc @@ HOMCSat.homc_of_hosat @@ HOSAT.Problem.of_dqsat dqsat
    | String -> print_endline @@ DQSAT.Problem.str_of dqsat

  let print_hosat hosat =
    match config.sat_format with
    | HOMC ->
        let module HOMCSat = HOMCSat.Solver.Make (struct
          let config = config.homc_sat
        end) in
        print_homc @@ HOMCSat.homc_of_hosat hosat
    | String -> print_endline @@ HOSAT.Problem.str_of hosat

  (* [pcsp_format Uchc_as_muclp]: the muCLP problem of the assertions the reader kept
     as written (the command line asks it to keep them for this format);
     printed with a first line saying which verdict is which *)
  let print_uchc_as_muclp () =
    match PCSP.Parser.get_last_plain_assertions () with
    | None ->
        Common.Refusal.refuse
          "pcsp_format Uchc_as_muclp needs an SMT-LIB input read without reader \
           switches"
    | Some (_, phis, (envs : SMT.Problem.envs)) ->
        let muclp = MuCLP.OfUchc.of_assertions phis envs.exi_senv in
        printf
          "/* muCLP form of a universally quantified Horn system: valid iff \
           the system is satisfiable */\n\
           %s\n"
          (MuCLP.Problem.str_of @@ printable_muclp muclp)

  let print_pcsp pcsp =
    let open Or_error in
    match config.pcsp_format with
    | Uchc_as_muclp -> return (print_uchc_as_muclp ())
    | Clauses ->
    preprocessor >>= fun (module Preprocessor) ->
    let defining_context =
      Poly.(config.smt_format = SMT2)
      && Smtlib2.has_supported_defining_context (Smtlib2.exported_fenv pcsp)
    in
    let pcsp =
      if defining_context
      then
        (* Assertion-only elimination can choose a predicate's interpretation
           without substituting it in known defining equations. Keep the full
           clauses as well as the definitions for this context-preserving
           export path; otherwise the exported file can be satisfiable where
           the input with its definitions is not. *)
        pcsp
      else
        (* the SMT-LIB2 form of a problem without dependency-quantified
           unknowns refuses a clause with two or more head atoms; with the
           preprocessor disabled the clauses are exactly the clausal form of
           the problem the check reads, so a problem that would be refused is
           refused before that form, which can be exponential, is built *)
        let before_cnf =
          if
            Poly.(config.smt_format = SMT2)
            && PCSP.Params.is_empty_dq_universals
                 (PCSP.Problem.params_of pcsp).PCSP.Params.dq_universals
          then Some Smtlib2.refuse_disjunctive_heads_early
          else None
        in
        snd
        @@ Preprocessor.preprocess ?before_cnf
             ~purpose:Preprocessing.Preprocessor.Purpose.decide pcsp
    in
    return @@ print_endline
    @@ (match config.smt_format with
      | SMT2 ->
          Smtlib2.of_pcsp ~id:None (*ToDo*)
            ~add_missing_forall:config.add_missing_forall
      | String -> PCSP.Problem.str_of)
    @@ pcsp

  (* [MuCLP] prints the query itself; [ECHC] and [UCHC] the clause system of
     [MuCLP.ToChc], headed by a comment saying which verdict of the system
     is which of the query; the two pfwCSP modes need MuVal and are printed
     by the dispatcher ([CoAR.Solver]), which never hands them here *)
  let print_muclp muclp =
    match config.muclp_format with
    | MuCLP ->
        print_endline @@ MuCLP.Problem.str_of @@ printable_muclp muclp
    | Fix_smt2 ->
        print_string @@ Smtlib2.of_muclp_fix ~id:None
        @@ with_concrete_fixpoints muclp
    | (ECHC | UCHC) as f -> (
        let target, name =
          match f with
          | ECHC -> (MuCLP.ToChc.ECHC, "ECHC")
          | _ -> (MuCLP.ToChc.UCHC, "UCHC")
        in
        match MuCLP.ToChc.of_muclp target muclp with
        | sys ->
            printf "; %s form of a muCLP query: satisfiable iff the query is %s\n%s"
              name
              (if sys.sat_iff_valid then "valid" else "invalid")
              (Smtlib2.of_clause_system ~id:None sys)
        | exception MuCLP.ToChc.Refused reason ->
            Common.Refusal.refuse "no %s form of this muCLP query: %s" name
              reason)
    | PfwCSP_primal | PfwCSP_dual ->
        failwith
          "Printer.print_muclp: the pfwCSP modes are printed by the \
           dispatcher, which reduces the query with MuVal first"

  (* [smt_format SMT2], the default, writes an SMT-LIB2 script; [String] the
     internal notation, which no SMT-LIB2 reader takes *)
  let print_smt phi =
    print_endline
    @@
    match config.smt_format with
    | SMT2 -> Smtlib2.of_smt ~id:None phi
    | String -> Ast.LogicOld.Formula.str_of phi

  let print_lts lts =
    match config.lts_format with
    | PCSP ->
        (* no reduction of an LTS to a pCSP exists in this tree; the MuCLP
           format is the one an LTS can be printed in *)
        Common.Refusal.refuse
          "lts_format PCSP: an LTS cannot be printed as a pCSP, since that \
           reduction has no implementation; use lts_format MuCLP"
    | MuCLP ->
        print_muclp @@ MuCLP.Util.of_lts ~print:(fun _ -> ()) lts
    | QFL noise -> (
        match lts with
        | lts, LTS.Problem.Buchi ->
            let qfl = QFL.LtsProb.of_lts ~noise lts in
            printf
              "/* a Buechi transition system as a probabilistic QFL problem, \
               %s noise */\n\
               %s"
              (QFL.LtsProb.str_of_noise noise)
              (QFL.Qhes.str_of qfl);
            Out_channel.flush stdout
        | _ ->
            Common.Refusal.refuse
              "lts_format QFL reads a transition system with a Buechi \
               condition only: use -p ltsbuchi")

  (* The tree automaton of the start type, as a [%BEGINA] section: the trivial
     tree automaton syntax the [.hors] and EHMTT readers accept, so the output
     can be pasted into such a file as its input or output automaton.  The
     definitions must have passed [RegTreeExpReader.check]. *)
  let print_xmltype defs =
    Format.printf "%%BEGINA@\n%a%%ENDA@."
      (Automata.TTA.pr Format.pp_print_string)
      (Grammar.RegTreeExp.tta_of defs)

  (* An HES file is read in the union dialect, an OCaml file by the inverse
     translation; a construct the requested format cannot express is an
     error naming it. *)
  let print_hfl filename =
    let open HFL in
    let read () =
      match snd (Filename.split_extension filename) with
      | Some "ml" -> HflOfOCaml.from_file filename
      | _ -> HflReader.from_file ~dialect:HflSyntax.Coar filename
    in
    try
      let hes = read () in
      match config.hfl_format with
      | "ocaml" ->
          print_string (HflToOCaml.print hes);
          Ok ()
      | "muclp" ->
          print_string (HflToMuCLP.to_text hes);
          Ok ()
      | d -> (
          match HflSyntax.dialect_of_string d with
          | Some dialect ->
              print_string (HflPrinter.print ~dialect hes);
              Ok ()
          | None -> Or_error.errorf "unknown hfl_format %S" d)
    with
    | HflReader.Refused msg | HflOfOCaml.Refused msg
    | HflPrinter.Unprintable msg | HflToMuCLP.Not_order1 msg ->
        Or_error.error_string ("refused: " ^ msg)

  (* Several problems (the queries of one file, or the components of a
     problem with vectors) are printed as one text that [-p qfl] reads back as
     them, in order ([QFL.Qhes.str_of_list]): one query with vectors when
     they differ only in equation bodies and the bound (a pGCL query with a
     vector of post-expectations), several queries of one system of equations,
     each after a comment line that says which, otherwise. *)
  let print_qfl ?header qfls =
    Option.iter header ~f:(fun h ->
        (* a block comment cannot contain its own terminator *)
        if String.is_substring h ~substring:"*/" then
          String.split_lines h
          |> List.iter ~f:(fun l -> print_endline ("// " ^ l))
        else printf "/*\n%s\n*/\n" h);
    if not (List.is_empty qfls) then print_string (QFL.Qhes.str_of_list qfls);
    Out_channel.flush stdout;
    Ok ()

  let print_homc_raw = print_homc
  let print_sat_raw = print_sat
  let print_dqsat_raw = print_dqsat
  let print_hosat_raw = print_hosat
  let print_pcsp_raw = print_pcsp
  let print_muclp_raw = print_muclp
  let print_smt_raw = print_smt
  let print_lts_raw = print_lts
  let print_xmltype_raw = print_xmltype
  let print_hfl_raw = print_hfl
  let print_qfl_raw = print_qfl

  let print_homc problem =
    with_bv_eval_policy (fun () -> print_homc_raw problem)

  let print_sat problem =
    with_bv_eval_policy (fun () -> print_sat_raw problem)

  let print_dqsat problem =
    with_bv_eval_policy (fun () -> print_dqsat_raw problem)

  let print_hosat problem =
    with_bv_eval_policy (fun () -> print_hosat_raw problem)

  let print_pcsp problem =
    with_bv_eval_policy (fun () -> print_pcsp_raw problem)

  let print_muclp problem =
    with_bv_eval_policy (fun () -> print_muclp_raw problem)

  let print_smt problem =
    with_bv_eval_policy (fun () -> print_smt_raw problem)

  let print_lts problem =
    with_bv_eval_policy (fun () -> print_lts_raw problem)

  let print_xmltype problem =
    with_bv_eval_policy (fun () -> print_xmltype_raw problem)

  let print_hfl filename =
    with_bv_eval_policy (fun () -> print_hfl_raw filename)

  let print_qfl ?header problems =
    with_bv_eval_policy (fun () -> print_qfl_raw ?header problems)
end

let make (config : Config.t) =
  (module Make (struct
    let config = config
  end) : SolverType)
