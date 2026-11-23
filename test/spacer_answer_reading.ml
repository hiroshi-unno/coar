(* Property test of how the Spacer backend reads the answer Spacer returns for
   an [unsat] query ([SPACER.Solver.read_answer]): each conjunct is a
   predicate definition or is reported unreadable, never silently dropped
   (only a conjunct that is [true] is), so that the backend knows when the
   predicates it fills with [true] must be checked against the clauses.
   Exits 0 when every case holds, 1 otherwise. *)
open Core
open Ast
open Ast.LogicOld

let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let vx = Term.mk_var x T_int.SInt
let vy = Term.mk_var y T_int.SInt
let app name args =
  Formula.mk_atom
  @@ Atom.mk_pvar_app (Ident.Pvar name)
       (List.map args ~f:(fun _ -> T_int.SInt))
       args
let positive = Formula.geq vx (T_int.zero ())
let all bounds phi = Formula.forall bounds phi
let xs = [ (x, T_int.SInt) ]

let failures = ref 0

let check name ~defined ~unreadable phi =
  let sol, bad = SPACER.Solver.read_answer phi in
  let got =
    List.sort ~compare:String.compare
    @@ List.map (Map.Poly.keys sol) ~f:Ident.name_of_tvar
  in
  let ok =
    Stdlib.( = ) got (List.sort ~compare:String.compare defined)
    && List.length bad = unreadable
  in
  if not ok then incr failures;
  printf "%s %s: defined [%s], %d unreadable\n"
    (if ok then "ok  " else "FAIL")
    name (String.concat ~sep:"," got) (List.length bad)

let read_problem input =
  let file = Filename_unix.temp_file "spacer_answer_reading" ".smt2" in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove file)
    ~f:(fun () ->
      Out_channel.write_all file ~data:input;
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)

(* reads [answer], fills what it leaves undefined with [true] and checks the
   result against the clauses of [input], an undecided clause counting as
   violated *)
let check_completed name ~expect input answer =
  let pcsp = read_problem input in
  let sol, _ = SPACER.Solver.read_answer answer in
  let sol =
    SPACER.Solver.complete_with_true (PCSP.Problem.senv_of pcsp) sol
  in
  let valid =
    SPACER.Solver.solution_valid ~timeout:(Some 5000) ~undecided_valid:false
      ~on_undecided:(fun () -> ())
      pcsp sol
  in
  let ok = Bool.equal valid expect in
  if not ok then incr failures;
  printf "%s %s: valid %b\n" (if ok then "ok  " else "FAIL") name valid

let () =
  (* [P(x) = x >= 0] is a definition *)
  check "equation" ~defined:[ "P" ] ~unreadable:0
    (all xs
       (Formula.eq (T_bool.of_formula (app "P" [ vx ]))
          (T_bool.of_formula positive)));
  (* [not Q(x)] defines [Q] as false, [R(x)] defines [R] as true *)
  check "constants" ~defined:[ "Q"; "R" ] ~unreadable:0
    (Formula.and_of
       [ all xs (Formula.mk_neg (app "Q" [ vx ])); all xs (app "R" [ vx ]) ]);
  (* an implication bounds [P] without defining it: unreadable, and the
     readable definition beside it is still read *)
  check "implication beside a definition" ~defined:[ "R" ] ~unreadable:1
    (Formula.and_of
       [
         all xs (Formula.mk_imply (app "P" [ vx ]) positive);
         all xs (app "R" [ vx ]);
       ]);
  (* [not S(x, x)] is not over distinct variables: it says nothing of
     [S(x, y)] with [x <> y], so it is not the definition [false] *)
  check "repeated argument" ~defined:[] ~unreadable:1
    (all xs (Formula.mk_neg (app "S" [ vx; vx ])));
  (* an argument that is not a variable *)
  check "non-variable argument" ~defined:[] ~unreadable:1
    (all xs (Formula.mk_neg (app "S" [ vx; T_int.zero () ])));
  ignore vy;
  (* [true] is dropped, not unreadable *)
  check "true" ~defined:[] ~unreadable:0 (Formula.mk_true ());
  (* the check of a completed solution: an unreadable bound on [P] leaves [P]
     to be filled with [true] *)
  let bound_p = all xs (Formula.mk_imply (app "P" [ vx ]) positive) in
  (* [P] must be false below 0, so [true] violates a clause: not valid *)
  check_completed "true for P violates a clause" ~expect:false
    "(set-logic HORN)\n\
     (declare-fun P (Int) Bool)\n\
     (assert (forall ((x Int)) (=> (>= x 0) (P x))))\n\
     (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))\n\
     (check-sat)\n"
    bound_p;
  (* [P] is only bounded from below and [R] is read as false: valid *)
  check_completed "true for P and the read R satisfy every clause"
    ~expect:true
    "(set-logic HORN)\n\
     (declare-fun P (Int) Bool)\n\
     (declare-fun R (Int) Bool)\n\
     (assert (forall ((x Int)) (=> (>= x 0) (P x))))\n\
     (assert (forall ((x Int)) (=> (and (R x) (< x 0)) false)))\n\
     (assert (forall ((x Int)) (=> (and (P x) (R x)) false)))\n\
     (check-sat)\n"
    (Formula.and_of [ bound_p; all xs (Formula.mk_neg (app "R" [ vx ])) ]);
  (* the same readable definition of [R] without the unreadable conjunct
     is still checked: [R] = true violates the last clause *)
  check_completed "a wrong readable definition is not valid" ~expect:false
    "(set-logic HORN)\n\
     (declare-fun R (Int) Bool)\n\
     (assert (forall ((x Int)) (=> (>= x 0) (R x))))\n\
     (assert (forall ((x Int)) (=> (and (R x) (< x 0)) false)))\n\
     (check-sat)\n"
    (all xs (app "R" [ vx ]));
  if !failures > 0 then (
    printf "%d case(s) failed\n" !failures;
    exit 1)
  else print_endline "all cases hold"
