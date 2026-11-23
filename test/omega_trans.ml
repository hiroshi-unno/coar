(* Does the syntactic translation of a probabilistic program and a parity
   automaton into QFL compute the probability of the property?

   [QFL.OmegaTrans.translate] builds one equation per reached (loop, automaton
   state, least priority) and a main function.  On programs without variables
   the equations are nullary, so the system's value is computed here by nested
   fixpoint iteration over its priority blocks (outermost first; least
   fixpoints from 0, greatest from 1) and compared with the probability
   worked out by hand.  The cases cover: a recurring event chosen with
   probability one half (GF a holds almost surely, FG a almost never); a
   branch into two loops (one half); a silent loop (no event infinitely
   often: 0 even for a formula every word satisfies); a terminating branch
   with terminal reward 0 and 1; and nested loops whose inner loop emits.
   Every generated system must also lie in the [0,1] fragment, and the
   plain translation (one equation per loop and every index) must give the
   main function the same value.

   Needs Spot's [ltl2tgba] (./ltl2tgba or on PATH).
   Run with:  dune build test/omega_trans.exe && ./_build/default/test/omega_trans.exe *)

open Core
open Ast
open Ast.LogicOld
module T = QFL.OmegaTrans
module U = QFL.UnitInterval

let checks = ref 0
let failures = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n" name)

let half = T_real.mk_real (Q.of_ints 1 2)
let tt = Formula.mk_true ()
let forever b = T.While (tt, b)
let ( >> ) a b = T.Seq (a, b)
let choice a b = T.Choice (half, a, b)

(* value of a nullary system: blocks of equal kind are iterated jointly, an
   inner block is solved afresh for each outer iterate *)
let value (preds : QFL.Pred.t list) main =
  let pvars = Set.Poly.of_list (List.map preds ~f:(fun p -> p.name)) in
  let body =
    Map.Poly.of_alist_exn
      (List.map preds ~f:(fun p -> (p.name, U.of_term pvars p.body)))
  in
  let name_of = function
    | Term.FunApp (FVar (x, _, _), _, _) | Term.Var (x, _, _) -> x
    | t -> failwithf "not an application: %s" (Term.str_of t) ()
  in
  let rec ev env : U.u -> float = function
    | Const q -> Q.to_float q
    | App t -> Map.Poly.find_exn env (name_of t)
    | Comb (ws, q) ->
        List.fold ws ~init:(Q.to_float q) ~f:(fun acc (w, u) ->
            acc +. (Q.to_float w *. ev env u))
    | Ite (c, a, b) ->
        if Formula.is_true (Evaluator.simplify (Formula.of_bool_term c)) then
          ev env a
        else ev env b
    | Opt _ | Integ _ | Draw _ -> failwith "not used here"
  in
  let blocks =
    List.group preds ~break:(fun a b ->
        not (Stdlib.( = ) a.QFL.Pred.kind b.QFL.Pred.kind))
  in
  let rec solve env = function
    | [] -> env
    | (block : QFL.Pred.t list) :: inner ->
        let start =
          match (List.hd_exn block).kind with Predicate.Mu -> 0. | _ -> 1.
        in
        let env =
          ref
            (List.fold block ~init:env ~f:(fun env p ->
                 Map.Poly.set env ~key:p.name ~data:start))
        in
        let stop = ref false and it = ref 0 in
        while (not !stop) && !it < 2000 do
          incr it;
          let full = solve !env inner in
          let next =
            List.fold block ~init:!env ~f:(fun e p ->
                Map.Poly.set e ~key:p.name
                  ~data:(ev full (Map.Poly.find_exn body p.name)))
          in
          stop :=
            List.for_all block ~f:(fun p ->
                Float.( < )
                  (Float.abs
                     (Map.Poly.find_exn next p.name
                     -. Map.Poly.find_exn !env p.name))
                  1e-12);
          env := next
        done;
        solve !env inner
  in
  Map.Poly.find_exn (solve Map.Poly.empty blocks) main

let case name ?reward formula prog expected =
  match OmegaAutomata.Dpa.of_ltl formula with
  | exception OmegaAutomata.Dpa.Refused r -> check (name ^ ": " ^ r) false
  | dpa ->
      let tr = T.translate ?reward ~vars:[] dpa prog in
      let qfl = T.problem tr ~init:[] ~bound:half in
      check (name ^ ": in the [0,1] fragment") (Result.is_ok (U.check qfl));
      let v = value tr.preds tr.main in
      (match U.to_mass_one qfl with
      | Error e -> check (name ^ ": to_mass_one refused: " ^ e) false
      | Ok m ->
          check (name ^ ": mass one after the rewrite") (U.is_mass_one m);
          let v1 = value m.preds tr.main in
          check
            (sprintf "%s: mass-one value %g, expected %g" name v1 expected)
            (Float.( < ) (Float.abs (v1 -. expected)) 1e-6));
      check
        (sprintf "%s: value %g, expected %g" name v expected)
        (Float.( < ) (Float.abs (v -. expected)) 1e-6);
      (* the plain translation (every index, not only the reached ones) has
         the reached system as a part closed under reference, so the main
         value must not move, and it has at least as many equations *)
      let plain = T.translate ?reward ~mode:T.Plain ~vars:[] dpa prog in
      let count t = List.sum (module Int) t.T.equations_by_priority ~f:snd in
      check
        (sprintf "%s: plain mode has %d equations, dep %d" name (count plain)
           (count tr))
        (count plain >= count tr);
      let vp = value plain.preds plain.main in
      check
        (sprintf "%s: plain-mode value %g, dep-mode value %g" name vp v)
        (Float.( < ) (Float.abs (vp -. v)) 1e-6)

let () =
  let ev a = T.Event a in
  let coin = forever (choice (ev "a") (ev "b")) in
  case "coin GF a" "G F a" coin 1.;
  case "coin FG a" "F G a" coin 0.;
  case "coin GF a and GF b" "G F a & G F b" coin 1.;
  let split = choice (forever (ev "a")) (forever (ev "b")) in
  case "split GF a" "G F a" split 0.5;
  case "split FG b" "F G b" split 0.5;
  case "split G !b" "G !b" split 0.5;
  case "silent loop" "G (a | !a)" (forever T.Skip) 0.;
  let term = choice (ev "a") (forever (ev "a")) in
  case "terminating, reward 0" "G F a" term 0.5;
  case "terminating, reward 1" ~reward:(fun _ -> T_real.rone ()) "G F a" term 1.;
  (* inner loop: each outer round emits a, then b a geometric number of times
     (at least once) *)
  let nested =
    forever (ev "a" >> T.While (tt, choice (ev "b") T.Skip) >> ev "c")
  in
  (* the inner [while true] never exits, so c never happens, and after the
     first a only b's and silent steps follow: a.s. infinitely many b's *)
  case "nested GF b" "G F b" nested 1.;
  case "nested GF c" "G F c" nested 0.;
  case "nested FG !a" "F G !a" nested 1.;
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
