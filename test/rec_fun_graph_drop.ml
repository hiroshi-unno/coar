(* Does dropping the proved constraints before the counted-recursion encoding
 * ([PCSP.RecFunGraph.drop_valid_encodable], behind PCSat's
 * [drop_proved]) keep its contract?
 *
 *   - on a problem in clause form and in formula form, with the validity
 *     question asked of Z3 (with the definitions): a constraint that mentions
 *     no unknown, applies the counted function and is valid by one unfolding
 *     ([forall x. sum x 0 = 0]) is dropped; one that needs induction to prove
 *     ([forall x k. x >= 0 => sum x k >= 0] holds, but no solver proves it from
 *     the definition alone, so it is kept), one that is invalid, one that
 *     mentions an unknown and one that applies no counted function are kept,
 *     the kept ones as the very values they were;
 *   - the number dropped is reported, and a problem from which nothing is
 *     dropped is returned as the same value;
 *   - every constraint asked about is one the encoding would rewrite
 *     ([encodable_clauses] holds it), never another;
 *   - the test can fail: a [valid] that answers [true] for everything drops
 *     the invalid constraint and the one with an unknown is still kept (the
 *     unknown test is the function's own, not the oracle's).
 *
 * Build and run from the repository root with
 *   dune build test/rec_fun_graph_drop.exe && ./_build/default/test/rec_fun_graph_drop.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let with_file text f =
  let file = Filename_unix.temp_file "rec_fun_graph_drop" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

let text =
  {|(set-logic HORN)
(define-fun-rec sum ((x Int) (k Int)) Int
  (ite (<= k 0) 0 (+ (sum x (- k 1)) x)))
(declare-fun p (Int Int) Bool)
(assert (forall ((x Int)) (= (sum x 0) 0)))
(assert (forall ((x Int) (k Int)) (=> (>= x 0) (>= (sum x k) 0))))
(assert (forall ((x Int)) (> (sum x 2) 100)))
(assert (forall ((x Int)) (=> (>= x 0) (p x 4))))
(assert (forall ((x Int) (y Int)) (=> (p x y) (>= (sum x y) (- 1000)))))
(assert (forall ((x Int)) (>= (* x x) 0)))
(check-sat)
|}

let clause_form pcsp =
  PCSP.Problem.to_cnf @@ PCSP.Problem.to_nnf @@ PCSP.Problem.normalize pcsp

let z3_valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None (get_fenv ())
      (Evaluator.elim_onepoint_singleton_and_split_binders phi)
  with
  | `Valid -> true
  | _ -> false

(* the constraints of [p] in a comparable form: clauses or formulas *)
let constraints p =
  match PCSP.Problem.clauses_of_opt ~full_clauses:false p with
  | Some cls -> `Clauses cls
  | None -> `Formulas (PCSP.Problem.formulas_of ~full_clauses:false p)

let count = function
  | `Clauses c -> Set.length c
  | `Formulas f -> Set.length f

let subset a b =
  match (a, b) with
  | `Clauses a, `Clauses b -> Set.is_subset a ~of_:b
  | `Formulas a, `Formulas b -> Set.is_subset a ~of_:b
  | _ -> false

let run form p =
  let asked = ref [] in
  let valid phi =
    asked := phi :: !asked;
    z3_valid phi
  in
  let p', n = PCSP.RecFunGraph.drop_valid_encodable ~valid p in
  check (sprintf "%s: one constraint dropped (%d)" form n) (n = 1);
  check
    (sprintf "%s: one fewer constraint, the rest kept as they were" form)
    (count (constraints p') = count (constraints p) - 1
    && subset (constraints p') (constraints p));
  (* the questions asked: only constraints that mention no unknown and apply
     the counted function (the three [sum] constraints without [p]) *)
  check
    (sprintf "%s: only the three encodable unknown-free constraints asked (%d)"
       form (List.length !asked))
    (List.length !asked = 3);
  check
    (sprintf "%s: every question applies sum and no unknown" form)
    (List.for_all !asked ~f:(fun phi ->
         Set.exists (Formula.fvar_apps_of phi) ~f:(function
           | Term.FunApp (FVar (g, _, _), _, _) ->
               String.equal (Ident.name_of_tvar g) "sum"
           | _ -> false)
         && Set.is_empty (Formula.pvs_of phi)));
  (* nothing dropped: the very value *)
  let p'', n'' = PCSP.RecFunGraph.drop_valid_encodable ~valid:(fun _ -> false) p in
  check (sprintf "%s: nothing proved, the problem itself" form)
    (n'' = 0 && phys_equal p'' p);
  (* mutant: an oracle that proves everything drops the invalid constraint
     too, and the property above fails for it *)
  let pm, nm = PCSP.RecFunGraph.drop_valid_encodable ~valid:(fun _ -> true) p in
  check
    (sprintf "%s: a lying oracle drops all three (the test can fail)" form)
    (nm = 3 && count (constraints pm) = count (constraints p) - 3)

let () =
  with_file text @@ fun file ->
  let raw = parse file in
  run "formulas" raw;
  let cl = clause_form raw in
  let encodable =
    PCSP.RecFunGraph.encodable_clauses (PCSP.Problem.params_of cl)
      (PCSP.Problem.clauses_of ~full_clauses:false cl)
  in
  check
    (sprintf "clauses: the encodable clauses are the four applying sum (%d)"
       (Set.length encodable))
    (Set.length encodable = 4);
  run "clauses" cl;
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
