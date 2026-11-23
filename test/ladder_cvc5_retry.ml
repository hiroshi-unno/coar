(* Does the cvc5 retry of the zero-unknown ladder
 * ([zero_unknown.external.cvc5_retry]) keep its contract?  Two parts.
 *
 * [PCSatCommon.Cvc5Proof.valid_within] answers [true] only when cvc5 printed
 * [unsat] for the negation:
 *   - a valid sequence fact (a read of [s ++ t] below [len s] is a read of
 *     [s]), whose printing holds Z3's [seq.nth_i], is proved, so the rename to
 *     [seq.nth] reaches cvc5 as the same question;
 *   - its invalid twin (the read is of [t]) is not, though cvc5 answers [sat]:
 *     a countermodel is never read;
 *   - valid and invalid linear facts: proved and not;
 *   - a text holding [seq.nth_u] is refused before cvc5 is asked, and a text
 *     cvc5 cannot parse reads as no proof;
 *   - a question cvc5 does not decide in its budget (no sum of two positive
 *     cubes is a cube, 1000 ms) returns no proof within the budget and the
 *     kill, about 3 s.
 *
 * [SeqInstantiation.prove_valid] with [undecided_piece_prover], over an [ask]
 * that proves nothing:
 *   - unset, the clause is undecided and nothing more is asked;
 *   - set, the prover is asked once per piece, only after every form of the
 *     piece was asked, about the largest of them ([best_built_form]); a
 *     prover's [true] proves the piece and its [false] leaves it undecided;
 *   - with cvc5 as the prover, the valid sequence clause is proved and its
 *     invalid twin is not.
 *
 * The resource limit and the record ([?rlimit], [COAR_CVC5_RETRY_LOG]):
 *   - a resource limit of one unit leaves the valid linear fact unproved, and
 *     a generous one (one million units) proves it, so the limit reaches cvc5
 *     and its [unknown] reads as no proof;
 *   - with the record on, the valid fact is still proved (the statistics lines
 *     cvc5 then prints are not read as its answer), and the record holds one
 *     line for it with outcome [unsat], the formula's size and a positive
 *     resource count; a call with the record off adds no line.
 *
 * A caller's budget ([SeqInstantiation.with_last_attempt_budget], which the
 * early pins set to their own per-question cap and whole budget): once it is
 * spent neither last attempt (the prover, the lemma route) is asked; within
 * it they are, and [last_attempt_ms] gives a prover the smaller of its own
 * budget and what is left; outside a scope, and after one returns or raises,
 * nothing is bounded.
 *
 * Mutation checks: reading cvc5's [sat] as a proof fails the invalid checks;
 * a [piece_proved] that never asks the prover fails the second part.
 *
 * Build and run from the repository root ([./cvc5] is looked up there) with
 *   dune build test/ladder_cvc5_retry.exe && ./_build/default/test/ladder_cvc5_retry.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation
module C = PCSatCommon.Cvc5Proof

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let ii = T_int.SInt
let si = T_seq.SSeq ii
let ivar n = Term.mk_var (Ident.Tvar n) ii
let svar n = Term.mk_var (Ident.Tvar n) si
let int n = T_int.mk_int (Z.of_int n)
let nth s k = T_seq.mk_nth ii s k
let len s = T_seq.mk_len ii s
let fenv = Map.Poly.empty
let s = svar "s"
let t = svar "t"
let i = ivar "i"

(* 0 <= i < len s  =>  (s ++ t)[i] = (s or t)[i] *)
let read_of ~valid =
  Formula.mk_imply
    (Formula.mk_and (Formula.leq (int 0) i) (Formula.lt i (len s)))
    (Formula.eq
       (nth (T_seq.mk_concat ii s t) i)
       (nth (if valid then s else t) i))

let linear ~valid =
  let x = ivar "x" in
  Formula.mk_imply
    (Formula.gt x (int 2))
    (Formula.gt x (int (if valid then 1 else 3)))

(* a valid fact no solver proves: a^3 + b^3 <> c^3 over positive integers *)
let fermat3 =
  let a = ivar "a" and b = ivar "b" and c = ivar "c" in
  let cube x = T_int.mk_mul x (T_int.mk_mul x x) in
  Formula.mk_imply
    (Formula.and_of
       [ Formula.gt a (int 0); Formula.gt b (int 0); Formula.gt c (int 0) ])
    (Formula.neq (T_int.mk_add (cube a) (cube b)) (cube c))

(* a valid pigeonhole fact (six integers in [0, 5) are not pairwise
   distinct): cvc5 1.4.2 spends about 30,000 resource units on it, so a limit
   of one unit cannot prove it; a simple linear fact is proved by 1.4.2 under
   one unit, before any unit is counted *)
let pigeonhole =
  let ps = List.init 6 ~f:(fun i -> Term.mk_var (Ident.Tvar (sprintf "p%d" i)) T_int.SInt) in
  let out_of_range p = [ Formula.lt p (T_int.zero ()); Formula.geq p (T_int.mk_int (Z.of_int 5)) ] in
  let rec pairs = function [] -> [] | p :: rest -> List.map rest ~f:(fun q -> Formula.eq p q) @ pairs rest in
  Formula.or_of (List.concat_map ps ~f:out_of_range @ pairs ps)

let () =
  let text =
    Z3Smt.Z3interface.elimination_query_text ~id:None fenv
      [ Formula.negate (read_of ~valid:true) ]
  in
  printf "printed: %s\n"
    (if String.is_substring text ~substring:"seq.nth_i" then "holds seq.nth_i"
     else "no seq.nth_i");
  check "a valid sequence read is proved"
    (C.valid_within ~ms:20000 ~id:None fenv (read_of ~valid:true));
  check "its invalid twin is not"
    (not (C.valid_within ~ms:20000 ~id:None fenv (read_of ~valid:false)));
  check "a valid linear fact is proved"
    (C.valid_within ~ms:20000 ~id:None fenv (linear ~valid:true));
  check "an invalid one is not"
    (not (C.valid_within ~ms:20000 ~id:None fenv (linear ~valid:false)));
  check "a text with seq.nth_u is refused"
    (Option.is_none (C.cvc5_text "(assert (= (seq.nth_u s 0) 1))"));
  check "a text with seq.nth_i is renamed"
    (match C.cvc5_text "(assert (= (seq.nth_i s 0) 1))" with
    | Some t ->
        String.is_substring t ~substring:"(seq.nth s 0)"
        && not (String.is_substring t ~substring:"nth_i")
    | None -> false);
  check "the integer/bit-vector conversions are renamed"
    (match C.cvc5_text "(assert (= (ubv_to_int ((_ int_to_bv 8) x)) 1))" with
    | Some t ->
        String.is_substring t ~substring:"(bv2nat ((_ int2bv 8) x))"
        && (not (String.is_substring t ~substring:"int_to_bv"))
        && not (String.is_substring t ~substring:"ubv_to_int")
    | None -> false);
  (let first = ref "" in
   let text =
     Option.value_exn
       (C.cvc5_text
          "(set-logic ALL)(declare-fun x () (_ BitVec 8))(assert (not (= ((_ \
           int_to_bv 8) (+ 1 (ubv_to_int x))) x)))")
   in
   let proved = C.unsat_within ~trace:(fun r -> first := r) ~ms:10000 text in
   printf "renamed conversion: %s\n" !first;
   check "a renamed conversion parses (an invalid one answered sat, no proof)"
     ((not proved) && String.equal !first "sat"));
  check "an unparsable text is no proof"
    (not (C.unsat_within ~ms:5000 "(assert (frobnicate))\n(check-sat)\n"));
  (* a constant array: cvc5 1.4.2 refuses it unless [--arrays-exp] is given,
     which [options_for] adds exactly for a text that spells [as const] *)
  (let const_text =
     "(set-logic ALL)\n\
      (declare-fun a () (Array Int Int))\n\
      (assert (= a ((as const (Array Int Int)) 0)))\n\
      (assert (= (select a 3) 1))\n\
      (check-sat)\n"
   in
   check "a constant array asks with --arrays-exp, other texts without"
     (List.equal String.equal (C.options_for const_text) [ "--arrays-exp" ]
     && List.is_empty
          (C.options_for
             "(declare-fun a () (Array Int Int))\n(assert (= (select a 3) 1))\n"));
   let first = ref "" in
   let proved =
     C.unsat_within ~trace:(fun r -> first := r) ~ms:10000 const_text
   in
   printf "constant array: %s\n" !first;
   check "a refutation over a constant array is read" proved);
  let started = Time_float.now () in
  let hard = C.valid_within ~ms:1000 ~id:None fenv fermat3 in
  let secs =
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) started)
  in
  printf "cubes at 1000 ms: %b in %.1f s\n" hard secs;
  check "an undecided question returns no proof within its budget and the kill"
    ((not hard) && Float.(secs < 4.5));
  (* the resource limit and the record *)
  check "a resource limit of one unit is no proof"
    (not (C.valid_within ~rlimit:1 ~ms:20000 ~id:None fenv pigeonhole));
  check "the same fact is proved under a generous limit"
    (C.valid_within ~rlimit:1_000_000 ~ms:20000 ~id:None fenv pigeonhole);
  check "a generous resource limit still proves"
    (C.valid_within ~rlimit:1_000_000 ~ms:20000 ~id:None fenv
       (linear ~valid:true));
  let log =
    sprintf "temp_cvc5_retry_log_p%d.txt" (Pid.to_int (Core_unix.getpid ()))
  in
  Core_unix.putenv ~key:"COAR_CVC5_RETRY_LOG" ~data:log;
  check "with the record on, the valid fact is still proved"
    (C.valid_within ~site:"test" ~ms:20000 ~id:None fenv (linear ~valid:true));
  Core_unix.unsetenv "COAR_CVC5_RETRY_LOG";
  ignore (C.valid_within ~ms:20000 ~id:None fenv (linear ~valid:true) : bool);
  let lines = In_channel.read_lines log in
  List.iter lines ~f:(printf "record: %s\n");
  check "the record holds one line: unsat, the size, a positive unit count"
    (match lines with
    | [ l ] -> (
        String.is_substring l ~substring:"site=test"
        && String.is_substring l ~substring:"outcome=unsat"
        && String.is_substring l
             ~substring:
               (sprintf "size=%d" (Formula.ast_size (linear ~valid:true)))
        &&
        match String.substr_index l ~pattern:"ru=" with
        | Some k -> (
            match Int.of_string_opt (String.drop_prefix l (k + 3)) with
            | Some n -> n > 0
            | None -> false)
        | None -> false)
    | _ -> false);
  Core_unix.unlink log;
  (* the hook *)
  let asked = ref [] in
  let prover_saw = ref [] in
  let ask form =
    asked := form :: !asked;
    `Undecided
  in
  let prove_with p clause =
    asked := [];
    prover_saw := [];
    Inst.undecided_piece_prover := p;
    let r =
      Inst.prove_valid ~enabled:true
        ~already_valid:(fun _ -> false)
        ~ask [ clause ]
    in
    Inst.undecided_piece_prover := None;
    r
  in
  let clause = read_of ~valid:true in
  let r0 = prove_with None clause in
  let n0 = List.length !asked in
  check "unset: undecided" (Stdlib.( = ) r0 `Undecided);
  let recording answer =
    Some
      (fun form ->
        prover_saw := (form, List.length !asked) :: !prover_saw;
        answer)
  in
  let r1 = prove_with (recording true) clause in
  check "set, prover true: valid" (Stdlib.( = ) r1 `Valid);
  check "set: the prover asked once per piece, after every form"
    (match !prover_saw with
    | [ (_, n) ] -> n = n0 && n = List.length !asked
    | _ -> false);
  check "set: the prover is given the largest form asked"
    (match !prover_saw with
    | [ (f, _) ] ->
        List.for_all !asked ~f:(fun g ->
            Formula.ast_size g <= Formula.ast_size f)
        && List.exists !asked ~f:(fun g -> Stdlib.( = ) g f)
    | _ -> false);
  let r2 = prove_with (recording false) clause in
  check "set, prover false: undecided" (Stdlib.( = ) r2 `Undecided);
  (* a caller's budget ([with_last_attempt_budget]): the prover is not asked
     once the budget is spent, is asked within it, and [last_attempt_ms]
     bounds a prover's own budget by what is left; outside a scope nothing
     changes, and the scope is undone on return and on raise *)
  let spent () = None and left ms () = Some ms in
  let r3 =
    Inst.with_last_attempt_budget spent (fun () ->
        prove_with (recording true) clause)
  in
  check "budget spent: the prover is not asked, the clause undecided"
    (Stdlib.( = ) r3 `Undecided && List.is_empty !prover_saw);
  let r4 =
    Inst.with_last_attempt_budget (left 300) (fun () ->
        prove_with (recording true) clause)
  in
  check "budget left: the prover is asked and its proof read"
    (Stdlib.( = ) r4 `Valid && List.length !prover_saw = 1);
  let lemma_saw = ref 0 in
  Inst.lemma_application_prover :=
    Some
      (fun _ ->
        incr lemma_saw;
        true);
  let r5 =
    Inst.with_last_attempt_budget spent (fun () -> prove_with None clause)
  in
  let r6 = prove_with None clause in
  Inst.lemma_application_prover := None;
  check "budget spent: the lemma route is not asked either"
    (Stdlib.( = ) r5 `Undecided && Stdlib.( = ) r6 `Valid && !lemma_saw >= 1);
  check "last_attempt_ms: unbounded outside a scope"
    (Stdlib.( = ) (Inst.last_attempt_ms 20000) (Some 20000));
  check "last_attempt_ms: the smaller of the two inside, none once spent"
    (Stdlib.( = )
       (Inst.with_last_attempt_budget (left 300) (fun () ->
            Inst.last_attempt_ms 20000))
       (Some 300)
    && Stdlib.( = )
         (Inst.with_last_attempt_budget (left 300) (fun () ->
              Inst.last_attempt_ms 100))
         (Some 100)
    && Stdlib.( = )
         (Inst.with_last_attempt_budget spent (fun () ->
              Inst.last_attempt_ms 100))
         None);
  check "the scope is undone on raise"
    ((try Inst.with_last_attempt_budget spent (fun () -> failwith "x")
      with Failure _ -> ())
     |> fun () -> Stdlib.( = ) (Inst.last_attempt_ms 7) (Some 7));
  let cvc5 = Some (fun form -> C.valid_within ~ms:20000 ~id:None fenv form) in
  check "cvc5 as the prover: the valid clause is proved"
    (Stdlib.( = ) (prove_with cvc5 (read_of ~valid:true)) `Valid);
  check "cvc5 as the prover: the invalid twin is not"
    (Stdlib.( = ) (prove_with cvc5 (read_of ~valid:false)) `Undecided);
  (* Operator compatibility must not change literals or capture user names. *)
  let literal_text = "(assert (distinct \"ubv_to_int\" \"bv2nat\"))\n" in
  check "conversion-looking strings keep their bytes"
    (Stdlib.( = ) (C.cvc5_text literal_text)
       (Some (literal_text ^ "(check-sat)\n")));
  let quoted_text = "(declare-fun |ubv_to_int x| () Int)\n" in
  check "conversion-looking quoted symbols keep their bytes"
    (Stdlib.( = ) (C.cvc5_text quoted_text)
       (Some (quoted_text ^ "(check-sat)\n")));
  let opaque_text = "; seq.nth_u\n(assert (= \"seq.nth_u\" \"seq.nth_u\"))\n" in
  check "out-of-range-looking comments and strings are not refused"
    (Stdlib.( = ) (C.cvc5_text opaque_text)
       (Some (opaque_text ^ "(check-sat)\n")));
  let unchanged =
    [
      ( "prefixes",
        "(declare-fun ubv_to_int_x () Int)(declare-fun seq.nth_i_x () \
         Int)(assert (= ubv_to_int_x seq.nth_i_x))" );
      ( "quoted callee",
        "(declare-fun |ubv_to_int| (Int) Int)(assert (= (|ubv_to_int| 0) 1))" );
      ("escaped quotes", "(assert (= \"a\"\"ubv_to_int\" \"a\"\"ubv_to_int\"))");
      ( "opaque annotation",
        "(assert (! true :qid ubv_to_int :custom (seq.nth_u s 0)))" );
      ( "sort and names",
        "(declare-sort seq.nth_i 0)(declare-fun ubv_to_int () seq.nth_i)" );
      ( "unused builtin-looking binder",
        "(assert (forall ((ubv_to_int Int)) true))" );
    ]
  in
  List.iter unchanged ~f:(fun (name, text) ->
      check
        (name ^ ": bytes retained")
        (Stdlib.( = ) (C.cvc5_text text) (Some (text ^ "(check-sat)\n"))));
  let rewritten =
    [
      ( "whitespace",
        "(assert (= (ubv_to_int\n((_\tint_to_bv 8) x)) 1))",
        "(assert (= (bv2nat\n((_\tint2bv 8) x)) 1))" );
      ( "quantifier body",
        "(assert (forall ((x (_ BitVec 8))) (= (ubv_to_int x) 0)))",
        "(assert (forall ((x (_ BitVec 8))) (= (bv2nat x) 0)))" );
      ( "let RHS and body",
        "(assert (let ((x (ubv_to_int b))) (= x (ubv_to_int c))))",
        "(assert (let ((x (bv2nat b))) (= x (bv2nat c))))" );
      ( "definition body",
        "(define-fun f ((x (_ BitVec 8))) Int (ubv_to_int x))",
        "(define-fun f ((x (_ BitVec 8))) Int (bv2nat x))" );
      ( "recursive definition",
        "(define-fun-rec f ((x (_ BitVec 8))) Int (ubv_to_int x))",
        "(define-fun-rec f ((x (_ BitVec 8))) Int (bv2nat x))" );
      ( "mutual definition",
        "(define-funs-rec ((f ((x (_ BitVec 8))) Int)) ((ubv_to_int x)))",
        "(define-funs-rec ((f ((x (_ BitVec 8))) Int)) ((bv2nat x)))" );
      ( "pattern",
        "(assert (! (= (ubv_to_int b) 0) :pattern ((ubv_to_int b)) :qid \
         ubv_to_int))",
        "(assert (! (= (bv2nat b) 0) :pattern ((bv2nat b)) :qid ubv_to_int))" );
      ( "no-pattern",
        "(assert (! (= (ubv_to_int b) 0) :no-pattern (ubv_to_int b)))",
        "(assert (! (= (bv2nat b) 0) :no-pattern (bv2nat b)))" );
    ]
  in
  List.iter rewritten ~f:(fun (name, text, expected) ->
      check
        (name ^ ": only operators rewritten")
        (Stdlib.( = ) (C.cvc5_text text) (Some (expected ^ "(check-sat)\n"))));
  List.iter
    [
      "(assert";
      "(assert (= \"unterminated ubv_to_int 0))";
      "(declare-fun bv2nat ((_ BitVec 8)) Int)(assert (= (ubv_to_int b) 0))";
      "(assert (forall ((bv2nat Int)) (= (ubv_to_int b) bv2nat)))";
      "(declare-fun ubv_to_int (Int) Int)(assert (= (ubv_to_int 0) 1))";
      "(define-fun f ((b (_ BitVec 8))) Int (let ((bv2nat 0)) (ubv_to_int b)))";
      "(declare-datatype D ((bv2nat)))(assert (= (ubv_to_int b) 0))";
    ] ~f:(fun text ->
      check "malformed/shadowing translations are refused"
        (Option.is_none (C.cvc5_text text)));
  let capture =
    Formula.mk_forall
      [ (Ident.Tvar "ubv_to_int_x", ii) ]
      (Formula.eq (ivar "ubv_to_int_x") (ivar "bv2nat_x"))
  in
  let literal =
    Formula.eq (T_string.make "ubv_to_int") (T_string.make "bv2nat")
  in
  List.iter
    [ ("literal", literal); ("capture", capture) ]
    ~f:(fun (name, phi) ->
      let text =
        Z3Smt.Z3interface.elimination_query_text ~id:None fenv
          [ Formula.negate phi ]
      in
      printf "original-%s: %s\n" name text;
      Option.iter (C.cvc5_text text) ~f:(printf "translated-%s: %s\n" name);
      check
        (name ^ ": the invalid formula is not proved")
        (not (C.valid_within ~ms:5000 ~id:None fenv phi)));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
