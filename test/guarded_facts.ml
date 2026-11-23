(* Does the forward application of guarded hypotheses ([PCSatCommon.GuardedFacts],
 * behind [zero_unknown.guarded_facts]) keep its contract?
 *
 * The contract: [form ~valid phi] is [`Proved] only when [phi] is valid and
 * [`Form psi] only with [psi] valid exactly when [phi] is ([psi] is
 * [new_facts => phi_split], every new fact a consequence of the negation of
 * [phi_split]), given a [valid] that is [true] only on valid formulas.
 *
 * With no argument, checked on built formulas, Z3 deciding (5 s each):
 *   - mask: [r[x] /\ x >= 0 /\ (forall v. r[v] /\ v >= 0 => p = (v div 64,
 *     v mod 64)) => fst p = x div 64] is proved (the instance at [x] meets
 *     the negated goal); its twin with goal [fst p = x div 32] is not, and its
 *     form has the tuple [p] split (no selector left);
 *   - unique: [r[x] /\ r[y] /\ (forall i j. r[i] /\ r[j] => i = j) =>
 *     x = y] is proved; its twin without [r[y]] derives nothing;
 *   - lie: a hypothesis whose instance keeps two disjuncts the facts do not
 *     refute derives nothing, and its (invalid) input is not proved;
 *   - each form is valid exactly when its input is, where Z3 decides both;
 *   - [applicable] holds where a fact matches a guard and not where none does;
 *   - [theory_facts_only] ([zero_unknown.guarded_facts (Guarded_facts theory_facts_only)]):
 *     [relation_read_fact] holds of [r[x]] and its negation and not of a
 *     bound or a Boolean [ite]; a relation chain that derives only [s[x]]
 *     gives a form without the switch and none with it (one input invalid,
 *     one valid by its arithmetic alone); a chain the
 *     rule proves is proved either way; [mask] and its twin give the same
 *     kind of outcome either way (their facts are arithmetic);
 *   - mutation: with an oracle that says [true] to everything, [lie] is
 *     "proved" -- so the checks above can fail.
 *
 * With file arguments (a dumped question's negation, [qN_native.smt2]),
 * prints what the rule derives and asks the form (20 s), a measurement.
 *
 * Build and run with
 *   dune build test/guarded_facts.exe && ./_build/default/test/guarded_facts.exe *)

open Core
open Ast
open Ast.LogicOld
module GF = PCSatCommon.GuardedFacts
module Z3i = Z3Smt.Z3interface

let valid_ms ms phi =
  match
    Z3i.check_valid ~timeout:(Some ms) ~fresh_solver:true ~id:None
      (Z3i.fenv_reached_by (get_fenv ()) phi)
      phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Unknown

let is_valid ms phi = match valid_ms ms phi with `Valid -> true | _ -> false

let replay file =
  let n =
    Formula.elim_let
    @@ SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  let phi = Formula.negate n in
  let t0 = Time_ns.now () in
  let r =
    GF.form ~trace:(fun s -> printf "  %s\n" (Lazy.force s)) ~valid:(is_valid 1000) phi
  in
  let el () = Time_ns.Span.to_sec (Time_ns.diff (Time_ns.now ()) t0) in
  match r with
  | `Proved -> printf "%s: proved by the rule (%.2f s)\n" file (el ())
  | `None -> printf "%s: nothing derived (%.2f s)\n" file (el ())
  | `Form psi ->
      let t1 = Time_ns.now () in
      let a = valid_ms 20000 psi in
      printf "%s: form of size %d, %s in %.2f s (rule %.2f s)\n" file
        (Formula.ast_size psi)
        (match a with `Valid -> "valid" | `Invalid -> "invalid" | `Unknown -> "undecided")
        (Time_ns.Span.to_sec (Time_ns.diff (Time_ns.now ()) t1))
        (el ())

(* ---- built cases ---- *)

let failures = ref 0

let check name ok =
  if ok then printf "ok   %s\n" name
  else (
    incr failures;
    printf "FAIL %s\n" name)

let iv name = Term.mk_var (Ident.Tvar name) T_int.SInt
let ii n = T_int.mk_int (Z.of_int n)

let pair_dt =
  let dt = Datatype.make "GP2" [ Datatype.mk_dt "GP2" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "gp2"
       ~sels:[ Datatype.mk_sel "gp2.0" T_int.SInt; Datatype.mk_sel "gp2.1" T_int.SInt ])

let pair_sort = T_dt.SDT pair_dt
let p = Term.mk_var (Ident.Tvar "p") pair_sort
let fst_ t = T_dt.mk_sel pair_dt "gp2.0" t
let snd_ t = T_dt.mk_sel pair_dt "gp2.1" t
let rsort = T_array.mk_array_sort T_int.SInt T_bool.SBool
let r = Term.mk_var (Ident.Tvar "r") rsort
let holds t = Formula.eq (T_array.mk_select T_int.SInt T_bool.SBool r t) (T_bool.mk_true ())
let forall vs body =
  Formula.mk_forall (List.map vs ~f:(fun v -> (Ident.Tvar v, T_int.SInt))) body

let ( ==> ) a b = Formula.mk_imply a b
let conj = Formula.and_of

(* the mask contract: [r] holds at [x] in range, and at every such [v] the
   pair is [(v div 64, v mod 64)] *)
let mask_premise =
  conj
    [ holds (iv "x"); Formula.geq (iv "x") (ii 0);
      forall [ "v" ]
        (conj [ holds (iv "v"); Formula.geq (iv "v") (ii 0) ]
        ==> conj
              [ Formula.eq (fst_ p) (T_int.mk_div Value.Euclidean (iv "v") (ii 64));
                Formula.eq (snd_ p) (T_int.mk_rem Value.Euclidean (iv "v") (ii 64)) ]) ]

let mask = mask_premise ==> Formula.eq (fst_ p) (T_int.mk_div Value.Euclidean (iv "x") (ii 64))
let mask_twin = mask_premise ==> Formula.eq (fst_ p) (T_int.mk_div Value.Euclidean (iv "x") (ii 32))

let unique_premise extra =
  conj
    ([ holds (iv "x");
       forall [ "i"; "j" ] (conj [ holds (iv "i"); holds (iv "j") ] ==> Formula.eq (iv "i") (iv "j")) ]
    @ extra)

let unique = unique_premise [ holds (iv "y") ] ==> Formula.eq (iv "x") (iv "y")
let unique_twin = unique_premise [] ==> Formula.eq (iv "x") (iv "y")

(* two disjuncts only a solver can judge, which the truthful oracle does not
   refute: neither [x < 10] nor [x > 3] follows from the facts *)
let lie =
  conj
    [ holds (iv "x"); Formula.geq (iv "x") (ii 0);
      forall [ "v" ] (conj [ holds (iv "v"); Formula.lt (iv "v") (ii 10); Formula.gt (iv "v") (ii 3) ] ==> Formula.eq (iv "q") (iv "v")) ]
  ==> Formula.eq (iv "q") (iv "x")

let no_fact =
  forall [ "v" ] (holds (iv "v") ==> Formula.eq (iv "q") (iv "v"))
  ==> Formula.eq (iv "q") (iv "x")

(* relation chains: every fact the rule derives is a read of a relation *)
let rel name = Term.mk_var (Ident.Tvar name) rsort
let holds_in a t =
  Formula.eq (T_array.mk_select T_int.SInt T_bool.SBool (rel a) t) (T_bool.mk_true ())

(* [s[x]] derived and nothing more: the input is invalid *)
let rel_chain =
  conj [ holds (iv "x"); forall [ "v" ] (holds (iv "v") ==> holds_in "s" (iv "v")) ]
  ==> holds_in "t" (iv "x")

(* [s[x]] then [t[x]], which meets the negated goal: proved by the rule *)
let rel_chain_proved =
  conj
    [ holds (iv "x");
      forall [ "v" ] (holds (iv "v") ==> holds_in "s" (iv "v"));
      forall [ "w" ] (holds_in "s" (iv "w") ==> holds_in "t" (iv "w")) ]
  ==> holds_in "t" (iv "x")

(* [s[x]] derived and nothing more; valid by its arithmetic alone *)
let rel_chain_valid =
  conj
    [ holds (iv "x");
      forall [ "v" ] (holds (iv "v") ==> holds_in "s" (iv "v"));
      Formula.geq (iv "x") (ii 1) ]
  ==> Formula.geq (iv "x") (ii 0)

(* [`Proved], the form's own validity, or nothing *)
let outcome ~valid phi =
  match GF.form ~valid phi with
  | `Proved -> `Proved
  | `None -> `None
  | `Form psi -> `Form (psi, valid_ms 5000 psi)

let proves ~valid phi =
  match outcome ~valid phi with
  | `Proved | `Form (_, `Valid) -> true
  | _ -> false

let built () =
  let valid = is_valid 5000 in
  GF.reset_question_count ();
  ignore (GF.form ~valid:(fun _ -> true) lie);
  let questions_per_lie = GF.question_count () in
  GF.reset_question_count ();
  let domains = 8 and repetitions = 2500 in
  List.init domains ~f:(fun _ ->
      Domain.spawn (fun () ->
          for _ = 1 to repetitions do
            ignore (GF.form ~valid:(fun _ -> true) lie)
          done))
  |> List.iter ~f:Domain.join;
  check "question count: concurrent calls lose no diagnostic evidence"
    (questions_per_lie > 0
    && GF.question_count () = domains * repetitions * questions_per_lie);
  (match outcome ~valid mask with
  | `Proved ->
      (* the contract's instance at [x] contradicts the negated goal: every
         disjunct refuted, so the rule alone proves it *)
      check "mask: proved by the rule" true
  | `Form (_, `Valid) -> check "mask: a form, valid" true
  | _ -> check "mask: proved" false);
  (match GF.form ~valid mask_twin with
  | `Form psi ->
      check "mask twin: the tuple is split (no selector of p left)"
        (not (String.is_substring (Formula.str_of psi) ~substring:"gp2."))
  | _ -> check "mask twin: a form" false);
  (match GF.form ~valid mask_twin with
  | `Form psi ->
      let child_ready = Atomic.make false in
      let child_go = Atomic.make false in
      let child =
        Domain.spawn (fun () ->
            Atomic.set child_ready true;
            while not (Atomic.get child_go) do
              Domain.cpu_relax ()
            done;
            GF.get_last_form ())
      in
      while not (Atomic.get child_ready) do
        Domain.cpu_relax ()
      done;
      ignore (GF.form ~valid rel_chain);
      Atomic.set child_go true;
      check "dump state: a child retains its own form after a parent overwrite"
        (match Domain.join child with
        | Some (inherited, _, _) -> phys_equal inherited psi
        | None -> false)
  | _ -> check "dump state: a form to retain" false);
  check "mask twin: not proved" (not (proves ~valid mask_twin));
  check "mask twin: input invalid" (Poly.equal (valid_ms 5000 mask_twin) `Invalid);
  check "unique: proved" (proves ~valid unique);
  check "unique twin: nothing derived"
    (match GF.form ~valid unique_twin with `None -> true | _ -> false);
  check "lie: not proved" (not (proves ~valid lie));
  check "lie: input invalid" (Poly.equal (valid_ms 5000 lie) `Invalid);
  (* every form agrees with its input where Z3 decides both *)
  List.iter [ ("mask", mask); ("mask twin", mask_twin); ("unique", unique) ]
    ~f:(fun (n, phi) ->
      match GF.form ~valid phi with
      | `Form psi -> (
          match (valid_ms 5000 phi, valid_ms 5000 psi) with
          | `Unknown, _ | _, `Unknown -> printf "skip %s: undecided\n" n
          | a, b -> check (n ^ ": form agrees with input") (Poly.equal a b))
      | _ -> ());
  (* [theory_facts_only]: a form whose derived facts are all relation reads
     is dropped, nothing else changes *)
  let tfo phi = GF.form ~theory_facts_only:true ~valid phi in
  check "relation read: r[x] yes, x >= 0 no, an ite no"
    (GF.relation_read_fact (holds (iv "x"))
    && GF.relation_read_fact (Formula.negate (holds (iv "x")))
    && (not (GF.relation_read_fact (Formula.geq (iv "x") (ii 0))))
    && not
         (GF.relation_read_fact
            (Formula.eq
               (T_bool.ifte (Formula.geq (iv "x") (ii 0)) (T_bool.mk_true ())
                  (T_bool.mk_false ()))
               (T_bool.mk_true ()))));
  List.iter
    [ ("rel chain", rel_chain); ("rel chain valid", rel_chain_valid) ]
    ~f:(fun (n, phi) ->
      check (n ^ ": a form without the switch")
        (match GF.form ~valid phi with `Form _ -> true | _ -> false);
      check (n ^ ": no form with theory_facts_only")
        (match tfo phi with `None -> true | _ -> false));
  check "rel chain: input invalid" (Poly.equal (valid_ms 5000 rel_chain) `Invalid);
  check "rel chain valid: input valid"
    (Poly.equal (valid_ms 5000 rel_chain_valid) `Valid);
  check "rel chain proved: proved by the rule, with and without the switch"
    (match (GF.form ~valid rel_chain_proved, tfo rel_chain_proved) with
    | `Proved, `Proved -> true
    | _ -> false);
  check "mask, mask twin: the same outcome with theory_facts_only"
    (List.for_all [ mask; mask_twin ] ~f:(fun phi ->
         match (GF.form ~valid phi, tfo phi) with
         | `Proved, `Proved -> true
         | `Form _, `Form _ -> true
         | _ -> false));
  check "applicable: mask yes, a hypothesis no fact matches no"
    (GF.applicable mask && not (GF.applicable no_fact));
  (* mutation: an oracle that refutes everything derives [q = x] from [lie] *)
  check "mutation: lying oracle proves the invalid lie"
    (proves ~valid:(fun _ -> true) lie);
  printf "%s\n" (if !failures = 0 then "ALL OK" else sprintf "%d FAILED" !failures);
  if !failures > 0 then exit 1

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | _ :: _ as files ->
      if Option.is_some (Sys.getenv "RANGE") then Z3i.set_int_to_bv_range true;
      GF.trace_questions := Option.is_some (Sys.getenv "TRACE");
      List.iter files ~f:replay
  | [] -> built ()
