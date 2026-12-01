(* The first validity level of the floating-point checker: a clause question
   proved through its rounding-error relaxation ([Ast.FpRelaxation]), each of
   its questions asked of a [z3] process under a wall-clock budget.

   Contract.  [valid ~ms ~id fenv phi] is [Proved] only when, for every
   conjunct [p] of [phi] (its top-level conjunction, each conjunct's leading
   universal binders removed), the questions of
   [FpRelaxation.relax (not p)] -- the relaxed negation over
   the reals, a free variable being NaN or infinite, and the failure of each
   rounded operation -- were each answered [unsat]; by the soundness
   theorem of [FpRelaxation], each [p], so [phi], is then valid in every interpretation of
   the values SMT-LIB leaves open.  Every other outcome ([Declined]: the
   formula is outside the relaxation's fragment; [Not_proved]: some question
   was answered otherwise, or not within [ms] -- a real question first within
   [nlsat_rlimit] resource units, see [decide]) says nothing about [phi], and
   in particular never that it is invalid: a model of the relaxation is not a
   floating-point execution.

   Why a process: a nonlinear real question is asked of Z3's nonlinear
   arithmetic solver ([set-logic QF_NRA] selects it), which the in-process
   pooled solver does not use, and a process's wall clock bounds it where a
   library call's own budget may not.  On the checker-cost pilot's
   relaxations of binary32 polynomial range properties, Z3 answered three of
   nine within 120 s, each in about 5 s, whose floating-point questions were
   undecided by Z3 and cvc5 at 120 s or 600 s. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

type outcome = Proved | Declined of string | Not_proved of string

let str_of_outcome = function
  | Proved -> "proved"
  | Declined why -> "declined: " ^ why
  | Not_proved why -> "not proved: " ^ why

(* the logic a question is asked in: [QF_NRA] when every variable is real or
   Boolean (Z3 then uses its nonlinear real solver), [ALL] otherwise *)
let logic_of phi =
  if
    Set.for_all (Formula.term_sort_env_of phi) ~f:(fun (_, s) ->
        match s with T_real.SReal | T_bool.SBool -> true | _ -> false)
    && not
         (Set.exists (Formula.funsyms_of phi) ~f:(fun s ->
              T_fp.is_fp_fsym s
              || match s with T_int.Int _ | T_irb.RealToInt | T_irb.IntToReal -> true | _ -> false))
  then "QF_NRA"
  else "ALL"

(* [answer ~ms ~id fenv phi]: the first line [z3] prints on the
   satisfiability of [phi] within [ms] milliseconds, or why none was read;
   [check] is the command that asks (default [(check-sat)]); with [rlimit],
   the question also carries Z3's resource limit [(set-option :rlimit n)] *)
let answer ?(check = "(check-sat)") ?rlimit ~ms ~id fenv phi =
  match Z3Smt.Z3interface.elimination_query_text ~id fenv [ phi ] with
  | exception e when not (Common.Timer.is_async e) -> "not printed"
  | text -> (
      let body =
        Option.value (String.chop_prefix text ~prefix:"(set-logic ALL)\n") ~default:text
      in
      let opts =
        match rlimit with
        | Some n -> sprintf "(set-option :rlimit %d)\n" n
        | None -> ""
      in
      let text = sprintf "(set-logic %s)\n%s%s%s\n" (logic_of phi) opts body check in
      match Filename_unix.temp_file ~in_dir:"." "temp_fprelax_" ".smt2" with
      | exception e when not (Common.Timer.is_async e) -> "no temporary file"
      | file ->
          Exn.protect
            ~finally:(fun () ->
              try Core_unix.unlink file with e when not (Common.Timer.is_async e) -> ())
            ~f:(fun () ->
              Out_channel.write_all file ~data:text;
              (* a diagnostic: with COAR_FPRELAX_DUMP=DIR, every question is
                 also written to DIR, as it was asked *)
              (match Sys.getenv "COAR_FPRELAX_DUMP" with
              | Some dir -> (
                  try Out_channel.write_all (dir ^ "/" ^ Filename.basename file) ~data:text
                  with e when not (Common.Timer.is_async e) -> ())
              | None -> ());
              Common.PhaseTime.event_here "z3-call/fp-relaxation";
              match
                Common.Util.Command.sync_command "timeout"
                  [
                    "-k"; "1";
                    Int.to_string (((ms + 999) / 1000) + 1);
                    Common.Util.Command.resolve_tool "z3";
                    "-smt2";
                    sprintf "-t:%d" ms;
                    file;
                  ]
                  []
              with
              | first :: _ -> String.strip first
              | [] -> "no output"
              | exception e when not (Common.Timer.is_async e) -> "no answer read"))

(* The deterministic budget of a real question.  Z3's default strategy
   for [QF_NRA] is a portfolio whose stages are cut by wall-clock limits of
   their own, so the work it does on a question, not only its speed, depends
   on the machine's load: on a binary32 Taylor-polynomial range property
   (44 real variables, degree 5) its [(check-sat)] spent 2.6 million
   resource units and 4.7 s on an idle host, and 3.3-7.4 million units,
   23-61 s, with one [unknown], with two runnable processes per core; the
   same question under [(check-sat-using qfnra-nlsat)] spent 2.09 million
   units in both conditions (3.9 s idle, 15 s loaded), the count identical
   in every run (Z3 5.1.0).  So a real question is first asked of
   [qfnra-nlsat] under [nlsat_rlimit] units, which decides it the same way
   whatever the load, and the wall clock ([kill_ms]) only stops a process
   that does not reach its limit.  [nlsat_rlimit] is what that solver spends
   in about 9 s on an idle host (0.54 million units per second on these
   questions), so it reaches the questions the [ms] budget of 10 s reached
   there and no further.  An answer other than [sat] or [unsat] falls back
   to the question as it was asked before, the default strategy within
   [ms]: a question that strategy decides is still decided; [sat] is final,
   since [qfnra-nlsat] is complete on real arithmetic and only [unsat] is
   read. *)
let nlsat_rlimit = 5_000_000

let decide ~ms ~kill_ms ~id fenv q =
  if String.equal (logic_of q) "QF_NRA" then
    match
      answer ~check:"(check-sat-using qfnra-nlsat)" ~rlimit:nlsat_rlimit
        ~ms:kill_ms ~id fenv q
    with
    | ("unsat" | "sat") as a -> a
    | _ -> answer ~ms ~id fenv q
  else answer ~ms ~id fenv q

(* [phi] as the conjuncts whose validity is its validity: its top-level
   conjunction split, and each conjunct's leading universal binders removed
   (validity of [forall x. p] is that of [p] with [x] free); [None] when two
   removed binders bind one name, which would merge two variables *)
let pieces_of phi =
  let rec conj = function
    | Formula.BinaryOp (Formula.And, p, q, _) -> conj p @ conj q
    | p -> [ p ]
  in
  let rec strip seen = function
    | Formula.Bind (Formula.Forall, senv, body, _) ->
        let xs = List.map senv ~f:fst in
        if List.exists xs ~f:(Set.mem seen) || List.contains_dup xs ~compare:Ident.tvar_compare
        then None
        else strip (Set.union seen (Set.Poly.of_list xs)) body
    | p -> Some p
  in
  Option.all (List.map (conj phi) ~f:(strip Set.Poly.empty))

(* the questions of one quantifier-free conjunct, in order: the relaxed
   negation first (the one a clause that is not valid fails), then the
   finiteness obligation (one floating-point question without arithmetic,
   and when that is not proved one with every conjunct), then the overflow
   obligation of each rounded operation *)
let valid_piece ~ms ~kill_ms ~id fenv phi =
  match FpRelaxation.relax (Formula.negate phi) with
  | Error why -> Declined why
  | Ok r ->
      (* the finiteness obligation: [finite_vars] first (no arithmetic), and
         when that is not proved, [finite_full], every conjunct with the
         non-finite disjunction, asked with Z3's "qffp" tactic (bit-blasting):
         a conjunct with operations is what rules a non-finite variable out
         when an operation's NaN or infinite result falsifies it, which
         [finite_vars] cannot see.  Measured on 33 counterexample questions
         of one float program that Z3 left undecided at 20 s, each with the
         non-finite disjunction added: Z3 5.1.0's command-line "qffp"
         answered 32 unsat in at most 0.2 s, where in the run that asked them
         the cheap obligation had been sat on most of that program's
         relaxations. *)
      let finite () =
        match r.FpRelaxation.finite_vars with
        | None -> None
        | Some q -> (
            match decide ~ms ~kill_ms ~id fenv q with
            | "unsat" -> None
            | a -> (
                match r.finite_full with
                | None -> Some (sprintf "finite: %s" a)
                | Some full -> (
                    match
                      answer ~check:"(check-sat-using qffp)" ~ms ~id fenv full
                    with
                    | "unsat" -> None
                    | b -> Some (sprintf "finite: %s; finite-full: %s" a b))))
      in
      let rec ask = function
        | [] -> Proved
        | (name, q) :: rest -> (
            match decide ~ms ~kill_ms ~id fenv q with
            | "unsat" -> ask rest
            | a -> Not_proved (sprintf "%s: %s" name a))
      in
      (* once [relaxed] is proved, a question with rounded operations first
         asks [failure_full] (one bit-precise question, under "qffp", that
         stands for the finiteness and every overflow obligation:
         [FpRelaxation]'s Theorem 3), and only when that is not proved the
         obligations one by one.  Why: a relaxed overflow question bounds a
         node's exact result only by what the relaxed premises say, and a
         candidate that constrains a float's value only through a relation
         between two floats leaves it unbounded there, while in floating
         point an overflowing operation gives an infinity that the
         question's own literals often rule out *)
      let one_by_one () =
        match finite () with
        | Some why -> Not_proved why
        | None ->
            ask (List.mapi r.overflow ~f:(fun k q -> (sprintf "overflow %d" k, q)))
      in
      match ask [ ("relaxed", r.relaxed) ] with
      | Proved -> (
          match r.failure_full with
          | Some full when not (List.is_empty r.overflow) -> (
              match answer ~check:"(check-sat-using qffp)" ~ms ~id fenv full with
              | "unsat" -> Proved
              | _ -> one_by_one ())
          | _ -> one_by_one ())
      | o -> o

let valid ?kill_ms ~ms ~id fenv phi =
  let kill_ms = Option.value kill_ms ~default:ms |> Int.max ms in
  match pieces_of phi with
  | None -> Declined "a universal binder reusing a name"
  | Some pieces ->
      List.fold_until pieces ~init:Proved
        ~f:(fun _ p ->
          match valid_piece ~ms ~kill_ms ~id fenv p with
          | Proved -> Continue Proved
          | o -> Stop o)
        ~finish:Fn.id
