(* A base session created with [~definitions:true] accepts a nonempty defining
   environment, and must answer [sat] only with a model that extends to a
   model of EVERY definition of the environment, not only of those the
   question reaches.  A definition the question never applies can still rule
   out the model: it can constrain a global the question reads, have no
   solution at all, carry a property no solution has, or constrain a term the
   theory leaves open ([x div 0]).  In each such case Z3 answers [sat] to the
   question with the definition left out, and a session that returned that
   [sat] would refute a Houdini atom the whole question proves.  Each case
   below therefore asks the same question twice: once with no definition,
   where the answer must be [sat] (so the case discriminates), and once
   through a definitions session over the environment, where it must not be.
   The positive direction is pinned too: an unused, terminating recursive
   definition leaves a satisfiable question [sat], with a model that gives
   the definition no value, and an unsatisfiable one [unsat].  A session
   created without [~definitions] still refuses every nonempty environment. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check label cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

module ZI = Z3Smt.Z3interface

let var s = Ident.Tvar s
let isort = T_int.SInt
let bsort = T_bool.SBool
let xv = var "sdc_x"
let x = Term.mk_var xv isort
let i n = T_int.mk_int (Z.of_int n)

let app name sort args =
  Term.mk_fsym_app
    (FVar (var name, List.map args ~f:(fun _ -> isort), sort))
    args

let env entries =
  Map.Poly.of_alist_exn (List.map entries ~f:(fun (s, e) -> (var s, e)))

let answer = function
  | `Sat _ -> "sat"
  | `Unsat -> "unsat"
  | `Unknown -> "unknown"

(* the answer of a definitions session over [fenv] to [base /\ ext] *)
let ask fenv base ext =
  let s = ZI.base_session_create ~definitions:true ~id:None () in
  if not (ZI.base_session_set ~id:None s fenv base) then `Unknown
  else ZI.base_session_check ~id:None s ~timeout:(Some 5000) fenv ext

(* a definition [fenv] does not let the session refute [base /\ ext], which
   Z3 answers [sat] without it *)
let refused label fenv base ext =
  let control = ask Map.Poly.empty base ext in
  printf "CASE %s control=%s\n%!" label (answer control);
  check (label ^ ": the question without the definition is sat")
    (match control with `Sat _ -> true | _ -> false);
  let got = ask fenv base ext in
  printf "CASE %s definitions=%s\n%!" label (answer got);
  check (label ^ ": no refutation under the definition")
    (match got with `Sat _ -> false | _ -> true);
  let plain = ZI.base_session_create ~id:None () in
  check (label ^ ": a session without ~definitions refuses the environment")
    (not (ZI.base_session_set ~id:None plain fenv base))

let () =
  (* CE1: [b x = (b x) xor g] has a solution only when the global [g] is
     false, so [x = 0 /\ g] has no model of the definition *)
  let gv = var "sdc_g" in
  let px = var "sdc_px" in
  let b_app t = app "sdc_b" bsort [ t ] in
  refused "consistent recursive definition fixing a global"
    (env
       [
         ( "sdc_b",
           ( [ (px, isort) ],
             bsort,
             T_bool.of_formula
               (Formula.mk_xor
                  (Formula.of_bool_term (b_app (Term.mk_var px isort)))
                  (Formula.of_bool_var gv)),
             true,
             Formula.mk_true () ) );
       ])
    [ Formula.eq x (i 0) ]
    (Formula.of_bool_var gv);
  (* CE2: [f x = f x + 1] has no solution *)
  let f_app t = app "sdc_f" isort [ t ] in
  refused "inconsistent recursive definition"
    (env
       [
         ( "sdc_f",
           ( [ (px, isort) ],
             isort,
             T_int.mk_add (f_app (Term.mk_var px isort)) (i 1),
             true,
             Formula.mk_true () ) );
       ])
    [ Formula.eq x (i 0) ]
    (Formula.geq x (i 0));
  (* CE3: an explicit body with a property no solution has *)
  refused "explicit definition with an unproved property"
    (env
       [
         ( "sdc_h",
           ([ (px, isort) ], isort, i 0, false, Formula.mk_false ()) );
       ])
    [ Formula.eq x (i 0) ]
    (Formula.geq x (i 0));
  (* CE4: [f x = if x div 0 = 1 then f x + 1 else 0] has a solution only in a
     structure where no [x div 0] is 1 *)
  let p = Term.mk_var px isort in
  let div0 t = T_int.mk_div Value.Euclidean t (i 0) in
  refused "recursive definition constraining division by zero"
    (env
       [
         ( "sdc_d",
           ( [ (px, isort) ],
             isort,
             T_bool.mk_if_then_else
               (T_bool.of_formula (Formula.eq (div0 p) (i 1)))
               (T_int.mk_add (app "sdc_d" isort [ p ]) (i 1))
               (i 0),
             true,
             Formula.mk_true () ) );
       ])
    [ Formula.eq (div0 x) (i 1) ]
    (Formula.geq x (i 0));
  (* the positive direction: an unused terminating sum *)
  let sum_env =
    env
      [
        ( "sdc_sum",
          ( [ (px, isort) ],
            isort,
            T_bool.mk_if_then_else
              (T_bool.of_formula (Formula.leq p (i 0)))
              (i 0)
              (T_int.mk_add p (app "sdc_sum" isort [ T_int.mk_sub p (i 1) ])),
            true,
            Formula.mk_true () ) );
      ]
  in
  let refuted = ask sum_env [ Formula.eq x (i 0) ] (Formula.mk_neg (Formula.geq x (i 1))) in
  printf "CASE unused total recursive definition, satisfiable: %s\n%!"
    (answer refuted);
  check "unused total recursive definition: sat accepted"
    (match refuted with `Sat _ -> true | _ -> false);
  check "unused total recursive definition: the model gives it no value"
    (match refuted with
     | `Sat model ->
         not
           (List.exists model ~f:(fun ((v, _), _) ->
                Ident.tvar_equal v (var "sdc_sum")))
     | _ -> false);
  let proved = ask sum_env [ Formula.eq x (i 0) ] (Formula.geq x (i 1)) in
  printf "CASE unused total recursive definition, unsatisfiable: %s\n%!"
    (answer proved);
  check "unused total recursive definition: unsat kept"
    (match proved with `Unsat -> true | _ -> false);
  printf "session_definitions_cert: %d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
