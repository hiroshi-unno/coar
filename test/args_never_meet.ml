(* Does [ExAtom.args_never_meet] claim that two argument lists never meet only where the equations
 * between them are false in every model, and does it see every such case among literals?
 *
 * The labeling asks, for each pair of a positive and a negative example atom of one predicate,
 * whether their arguments can be made equal, and for each pair of a clause head and a decided
 * negative whether they can be the same atom. On inputs whose examples are mostly ground, nearly
 * every pair holds different literals at some position, and the function answers those without a
 * solver call. What must hold:
 *   - soundness: whenever it answers [true], the conjunction of the equations, with anything else
 *     conjoined (a guard over free variables), simplifies to [false] under the evaluator, which
 *     needs no solver;
 *   - completeness on literals: two lists of integer or real literals of one length that differ
 *     somewhere are always claimed;
 *   - conservatism: equal lists, a variable at every differing position, lists of different
 *     lengths, and a literal written as an application ([- 1] as a negation of [1]) are not
 *     claimed;
 *   - inside constructor applications and sequence literals (built from [seq.empty], [seq.unit]
 *     and [seq.++]): a claim only where Z3 finds the equations unsatisfiable, and on ground
 *     random terms a claim exactly where Z3 does; a variable sequence, a selector or a sequence
 *     operator other than the three is never looked into.
 *
 * No benchmark states this: which pairs the labeling meets depends on the examples a CEGIS run
 * happens to draw, so the argument lists are built here.
 *
 * Build and run with
 *   dune build test/args_never_meet.exe && ./_build/default/test/args_never_meet.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let i n = T_int.mk_int (Z.of_int n)
let r n = T_real.mk_real (Q.of_int n)
let v n = Term.mk_var (Ident.Tvar n) T_int.SInt
let meet = ExAtom.args_never_meet

(* a record of two integers and a two-constructor option over integers, the shapes of a Rust
   range and of an [Option<isize>] as a front end writes them *)
let pair_dt =
  let dt = Datatype.make "P2" [ Datatype.mk_dt "P2" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "p2"
       ~sels:
         [
           Datatype.mk_sel "p2_0" T_int.SInt; Datatype.mk_sel "p2_1" T_int.SInt;
         ])

let opt_dt =
  let dt = Datatype.make "Opt" [ Datatype.mk_dt "Opt" [] ] Datatype.FDt in
  let dt = Datatype.add_cons dt (Datatype.mk_cons "none" ~sels:[]) in
  Datatype.add_cons dt
    (Datatype.mk_cons "some" ~sels:[ Datatype.mk_sel "some_0" T_int.SInt ])

let p2 a b = T_dt.mk_cons pair_dt "p2" [ a; b ]
let none = T_dt.mk_cons opt_dt "none" []
let some a = T_dt.mk_cons opt_dt "some" [ a ]
let semp = T_seq.mk_empty T_int.SInt
let sunit = T_seq.mk_unit T_int.SInt
let scat = T_seq.mk_concat T_int.SInt
let sseq l = List.fold l ~init:semp ~f:(fun acc e -> scat acc (sunit e))
let svar n = Term.mk_var (Ident.Tvar n) (T_seq.mk_seq_sort T_int.SInt)

(* Z3's reading of "these two lists are equal": [true] when unsatisfiable *)
let z3_unsat a1 a2 =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
      [ Formula.and_of (List.map2_exn a1 a2 ~f:Formula.eq) ]
  with
  | `Unsat -> true
  | _ -> false

(* the evaluator's reading of "these two lists are equal, under a guard" *)
let eval_false ?(guard = Formula.mk_true ()) a1 a2 =
  Formula.is_false @@ Evaluator.simplify
  @@ Formula.and_of (guard :: List.map2_exn a1 a2 ~f:Formula.eq)

let () =
  check "differing integer literals at one position"
    (meet [ i 0; i 16 ] [ i 0; i 17 ]);
  check "differing negative integer literals" (meet [ i (-1) ] [ i 1 ]);
  check "differing real literals" (meet [ r 1 ] [ r 2 ]);
  check "a variable elsewhere does not hide a literal clash"
    (meet [ v "x"; i 3 ] [ i 5; i 4 ]);
  check "equal literal lists are not claimed"
    (not (meet [ i 1; i 2 ] [ i 1; i 2 ]));
  check "a variable at the only differing position is not claimed"
    (not (meet [ i 1; v "x" ] [ i 1; i 2 ]));
  check "lists of different lengths are not claimed"
    (not (meet [ i 1 ] [ i 2; i 3 ]));
  check "an empty pair is not claimed" (not (meet [] []));
  check "a literal written as a negation is not claimed, even where it is equal"
    (not (meet [ T_int.mk_neg (i 1) ] [ i (-1) ]));
  check "a literal written as a negation is not claimed where it differs"
    (not (meet [ T_int.mk_neg (i 1) ] [ i 2 ]));
  (* soundness and completeness over random lists of literals and variables *)
  Random.init 20260930;
  let gen () =
    List.init
      (1 + Random.int 5)
      ~f:(fun _ ->
        match Random.int 4 with
        | 0 -> v (sprintf "x%d" (Random.int 3))
        | _ -> i (Random.int 4 - 1))
  in
  let claimed = ref 0 in
  for k = 1 to 2000 do
    let a1 = gen () in
    let a2 =
      if Random.bool () then
        List.map a1 ~f:(fun t ->
            if Random.int 3 = 0 then i (Random.int 4 - 1) else t)
      else gen ()
    in
    if List.length a1 = List.length a2 then begin
      let guard = Formula.geq (v "g") (i k) in
      if meet a1 a2 then (
        incr claimed;
        check (sprintf "sound on random pair %d" k) (eval_false ~guard a1 a2));
      let all_lit = List.for_all ~f:T_int.is_int in
      if all_lit a1 && all_lit a2 then
        check
          (sprintf "complete on literal pair %d" k)
          (Bool.equal (meet a1 a2) (eval_false a1 a2))
    end
    else check (sprintf "different lengths %d" k) (not (meet a1 a2))
  done;
  check "the random pairs include claimed ones" (!claimed > 100);
  (* constructors and sequence literals *)
  check "different constructors" (meet [ none ] [ some (i 0) ]);
  check "one constructor, differing literal argument"
    (meet [ p2 (i 0) (i 0) ] [ p2 (i 5) (i 6) ]);
  check "one constructor, variable at the only differing argument"
    (not (meet [ p2 (v "x") (i 6) ] [ p2 (i 5) (i 6) ]));
  check "a variable beside a differing literal inside a constructor"
    (meet [ p2 (v "x") (i (-6)) ] [ p2 (i 0) (i 0) ]);
  check "equal records are not claimed"
    (not (meet [ p2 (i 1) (i 2) ] [ p2 (i 1) (i 2) ]));
  check "empty against a unit" (meet [ semp ] [ sunit (i 0) ]);
  check "units with differing elements" (meet [ sunit (i 0) ] [ sunit (i 1) ]);
  check "a concatenation read as its elements"
    (not (meet [ scat semp (sunit (i 5)) ] [ sunit (i 5) ]));
  check "concatenations of different lengths"
    (meet [ sseq [ i 1; v "x" ] ] [ sseq [ i 1 ] ]);
  check "a sequence variable is not looked into"
    (not (meet [ svar "s" ] [ sunit (i 0) ]));
  check "a concatenation with a sequence variable is not looked into"
    (not (meet [ scat (svar "s") (sunit (i 0)) ] [ sunit (i 1) ]));
  check "a selector is not looked into"
    (not (meet [ T_dt.mk_sel pair_dt "p2_0" (p2 (i 0) (i 0)) ] [ i 1 ]));
  List.iter
    [
      ([ none ], [ some (i 0) ]);
      ([ p2 (i 0) (i 0) ], [ p2 (i 5) (i 6) ]);
      ([ semp ], [ sunit (i 0) ]);
      ([ sseq [ i 1; v "x" ] ], [ sseq [ i 1 ] ]);
      ([ p2 (v "x") (i (-6)) ], [ p2 (i 0) (i 0) ]);
    ]
    ~f:(fun (a1, a2) ->
      check
        (sprintf "Z3 agrees: %s vs %s"
           (String.concat ~sep:"," (List.map a1 ~f:Term.str_of))
           (String.concat ~sep:"," (List.map a2 ~f:Term.str_of)))
        (z3_unsat a1 a2));
  let gen_int () =
    if Random.int 5 = 0 then v (sprintf "y%d" (Random.int 2))
    else i (Random.int 3)
  in
  let gen_struct ~ground () =
    let gi () = if ground then i (Random.int 3) else gen_int () in
    match Random.int 3 with
    | 0 -> p2 (gi ()) (gi ())
    | 1 -> if Random.bool () then none else some (gi ())
    | _ ->
        let l = List.init (Random.int 3) ~f:(fun _ -> gi ()) in
        if (not ground) && Random.int 4 = 0 then scat (svar "t") (sseq l)
        else sseq l
  in
  let same_shape t1 t2 = Stdlib.( = ) (Term.sort_of t1) (Term.sort_of t2) in
  let structured_claims = ref 0 in
  for k = 1 to 300 do
    let ground = k mod 2 = 0 in
    let t1 = gen_struct ~ground () in
    let t2 =
      let rec draw n =
        let t = gen_struct ~ground () in
        if same_shape t1 t || n = 0 then t else draw (n - 1)
      in
      draw 20
    in
    if same_shape t1 t2 then begin
      let claimed = meet [ t1 ] [ t2 ] in
      if claimed then incr structured_claims;
      let unsat = z3_unsat [ t1 ] [ t2 ] in
      if claimed then
        check
          (sprintf "sound on structured pair %d: %s vs %s" k (Term.str_of t1)
             (Term.str_of t2))
          unsat;
      if ground then
        check
          (sprintf "complete on ground structured pair %d: %s vs %s" k
             (Term.str_of t1) (Term.str_of t2))
          (Bool.equal claimed unsat)
    end
  done;
  check "the structured pairs include claimed ones" (!structured_claims > 30);
  printf
    "args_never_meet: %d passed, %d failed (%d random pairs claimed, %d \
     structured)\n"
    !ok !bad !claimed !structured_claims;
  if !bad > 0 then exit 1
