(* Which indices a body atom may be instantiated at, and whether the rule that
   chose them was able to account for the input.

   Braine, Gonnord and Monniaux ("Data Abstraction: A General Framework to
   Handle Program Verification of Data Structures", Static Analysis, 2021) give
   the instantiation heuristic for cell abstraction as two algorithms: a
   syntactic walk collecting the indices of an array relevant to a context, and
   a wrapper turning that set into (index, value) pairs.  Their completeness
   result is CONDITIONAL on the walk: strongly complete whenever the walk did
   not have to give up.

   The condition is what this test is for.  Every collection rule returns
   something, so a wrong one still looks like it is working; the give-up marker
   returns nothing on the happy path, so a missing one looks like nothing at
   all -- and then an input outside the hypothesis is indistinguishable from one
   inside it, which is exactly what a failure to answer cannot be attributed to
   or cleared of.  Three shapes make the walk give up and each occurs in this
   tree's own corpus: an index mentioning a variable bound between it and the
   atom, the array met whole rather than under a read, and an array argument
   that is not a chain of stores over a variable -- a lambda, which is how a
   shifting slice reaches a predicate in Rust-derived input.

   No benchmark can state any of this: an input records a problem, not the index
   set a rule derives from it, and the module is reached by no configuration, so
   a corpus run exercises none of it.  So the clauses are built directly.
     dune build test/cell_relevant.exe && ./_build/default/test/cell_relevant.exe *)
open Core
open Ast
module R = Preprocessing.CellAbstraction

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = Logic.IntTerm.SInt
let v x = Logic.Term.mk_var (Ident.Tvar x)
let sel a i = Logic.Term.mk_apps (Logic.ArrayTerm.mk_select int int) [ a; i ]
let sto a i x = Logic.Term.mk_apps (Logic.ArrayTerm.mk_store int int) [ a; i; x ]
let num n = Logic.IntTerm.mk_int (Z.of_int n)
let add a b = Logic.Term.mk_apps (Logic.IntTerm.mk_add ()) [ a; b ]

(* [lambda k. body] -- the shape an array literal takes, and the one whose
   indices are unusable outside it *)
let lam x body = Logic.Term.mk_lambda [ (Ident.Tvar x, int) ] body

(* Terms are compared structurally rather than by their printed form: the
   printer is a diagnostic here and a change to it would silently turn these
   into vacuous checks. *)
let has r t =
  List.exists r.R.idxs ~f:(fun (_, t') -> Stdlib.compare t t' = 0)

let offers l t = List.exists l ~f:(fun t' -> Stdlib.compare t t' = 0)

let () =
  (* 1. a read in the context contributes its index, and the walk accounts for
     the input *)
  let r = R.relevant ~arg:(v "a") ~ctx:[ sel (v "a") (v "i") ] in
  check "read contributes its index" (has r (v "i"));
  check "read alone does not give up" (not (R.top r));

  (* 2. a read of a DIFFERENT array contributes nothing: the rule is about one
     argument, which is what a per-sort pool loses *)
  let r = R.relevant ~arg:(v "a") ~ctx:[ sel (v "b") (v "j") ] in
  check "another array's read is not offered" (not (has r (v "j")));

  (* 3. the argument's own stored indices, which the context need not read *)
  let r = R.relevant ~arg:(sto (v "a") (v "k") (num 7)) ~ctx:[ num 0 ] in
  check "a stored index is relevant" (has r (v "k"));
  check "a store chain over a variable is accounted for" (not (R.top r));

  (* 4. an index written under a binder cannot be lifted out, and the rule says
     so rather than offering a term whose variable would be free *)
  let r = R.relevant ~arg:(v "a") ~ctx:[ lam "s" (sel (v "a") (add (num 1) (v "s"))) ] in
  check "a bound index is not offered" (List.is_empty r.R.idxs);
  check "a bound index gives up" (R.top r);
  check "a bound index says WHICH shape"
    (Stdlib.compare r.R.gave_up [ R.Bound_index ] = 0);

  (* 5. an argument that is not a store chain over a variable -- the lambda an
     array literal is -- is outside the rule entirely *)
  let r = R.relevant ~arg:(lam "s" (num 0)) ~ctx:[ sel (v "a") (v "i") ] in
  check "a lambda argument gives up" (R.top r);
  check "a lambda argument says WHICH shape"
    (Stdlib.compare r.R.gave_up [ R.Not_a_store_chain ] = 0);
  check "a lambda argument offers nothing" (List.is_empty r.R.idxs);

  (* 6. the array met whole rather than under a read: the context may depend on
     every index of it *)
  let r = R.relevant ~arg:(v "a") ~ctx:[ v "a" ] in
  check "an opaque occurrence gives up" (R.top r);
  check "an opaque occurrence says WHICH shape"
    (Stdlib.compare r.R.gave_up [ R.Opaque_use ] = 0);

  (* 7. a read AND an opaque occurrence: the indices are still collected, since
     instantiating at them stays sound, and the marker still fires *)
  let r = R.relevant ~arg:(v "a") ~ctx:[ sel (v "a") (v "i"); v "a" ] in
  check "give-up does not discard what was found" (has r (v "i"));
  check "give-up survives a good read beside it" (R.top r);
  check "the shape reported beside a good read is the opaque one"
    (Stdlib.compare r.R.gave_up [ R.Opaque_use ] = 0);


  (* 7a. two shapes at once are both reported, since they are repaired in
     different places and a caller choosing what to do needs both *)
  let r =
    R.relevant ~arg:(v "a")
      ~ctx:[ lam "s" (sel (v "a") (add (num 1) (v "s"))); v "a" ]
  in
  check "two give-up shapes are both reported"
    (Stdlib.compare (List.sort r.R.gave_up ~compare:Stdlib.compare)
       (List.sort [ R.Bound_index; R.Opaque_use ] ~compare:Stdlib.compare)
     = 0);

  (* 8. the wrapper: relevant indices first, fallbacks after, never empty *)
  R.reset_incomplete ();
  let l = R.insts ~si:int ~arg:(v "a") ~ctx:[ sel (v "a") (v "i") ] ~fallbacks:[ v "h" ] in
  check "insts offers the relevant index" (offers l (v "i"));
  check "insts offers the fallback" (offers l (v "h"));
  check "a complete call is not counted" (!R.incomplete_args = 0);

  R.reset_incomplete ();
  let l = R.insts ~si:int ~arg:(lam "s" (num 0)) ~ctx:[ num 0 ] ~fallbacks:[] in
  check "insts is never empty" (not (List.is_empty l));
  check "an incomplete call is counted" (!R.incomplete_args = 1);

  (* 9. the wrapper filters by index sort, since an argument's indices are its
     own sort's and a clause may hold arrays of several *)
  let real = Logic.RealTerm.SReal in
  let l = R.insts ~si:real ~arg:(v "a") ~ctx:[ sel (v "a") (v "i") ] ~fallbacks:[] in
  check "an index of another sort is not offered" (not (offers l (v "i")));

  (* 10. cell width: what an m-cell abstraction can SAY, made syntactic.  The
     three cases are the ones the design states, and they are the whole accept
     criterion: a predicate wider than the configured m cannot be expressed, and
     the tool should report that rather than mis-lift it silently. *)
  let a = Ident.Tvar "a" in
  let eq x y = Logic.Term.mk_apps (Logic.BoolTerm.mk_eq int) [ x; y ] in
  let leq x y = Logic.Term.mk_apps (Logic.ExtTerm.mk_leq ()) [ x; y ] in
  check "width of a[i] = 0 is 1"
    (R.width_of ~avar:a (eq (sel (v "a") (v "i")) (num 0)) = 1);
  check "width of a[i] <= a[j] is 2"
    (R.width_of ~avar:a (leq (sel (v "a") (v "i")) (sel (v "a") (v "j"))) = 2);
  check "width of a[i] + a[j] = a[k] is 3"
    (R.width_of ~avar:a
       (eq
          (add (sel (v "a") (v "i")) (sel (v "a") (v "j")))
          (sel (v "a") (v "k")))
     = 3);
  check "width counts DISTINCT indices, not occurrences"
    (R.width_of ~avar:a (eq (sel (v "a") (v "i")) (sel (v "a") (v "i"))) = 1);
  check "another array does not add width"
    (R.width_of ~avar:a (leq (sel (v "a") (v "i")) (sel (v "b") (v "j"))) = 1);

  (* the maximum is taken per ATOM and not over the whole formula: two
     single-cell facts conjoined are expressible at m = 1, and reporting 2 there
     would send a reader to widen a space that is already wide enough *)
  let conj x y = Logic.Term.mk_apps (Logic.BoolTerm.mk_and ()) [ x; y ] in
  let w, _ =
    R.max_width_of ~avars:[ a ]
      (conj (eq (sel (v "a") (v "i")) (num 0)) (eq (sel (v "a") (v "j")) (num 1)))
  in
  check "two single-cell facts conjoined are width 1" (w = 1);
  let w, witness =
    R.max_width_of ~avars:[ a ]
      (conj
         (eq (sel (v "a") (v "i")) (num 0))
         (leq (sel (v "a") (v "i")) (sel (v "a") (v "j"))))
  in
  check "the maximum is the widest atom" (w = 2);
  check "the widest atom is reported with its width" (Option.is_some witness);

  (* 11. the live route's completeness condition: was the index a refutation
     named among the cells the next round offered?  The clause-driven rule
     answers this statically by refusing shapes it cannot account for; the live
     set is built by counting off a counterexample's array, so there is nothing
     to refuse and the only honest check is after the fact.  A miss is not a
     defect -- it separates "the space could not say it" from "the space was
     never asked", which no verdict distinguishes. *)
  let module Q = PCSatCommon.CellQual in
  let witness_state = Q.WitnessState.create () in
  let other_witness_state = Q.WitnessState.create () in
  check "nothing is missed before any refutation"
    (List.is_empty
       (Q.note_offer witness_state (List.map ~f:Z.of_int [ 0; 1; 2 ])));
  Q.record_witness witness_state (Z.of_int 7);
  check "another run does not inherit the recorded witness"
    (List.is_empty (Q.witnesses other_witness_state));
  check "a witness outside the offer is reported"
    (List.equal Z.equal
       (Q.note_offer witness_state (List.map ~f:Z.of_int [ 0; 1; 2 ]))
       [ Z.of_int 7 ]);
  check "another run does not inherit the reported miss"
    (List.is_empty (Q.unoffered other_witness_state));
  check "and is reported ONCE, not on every round"
    (List.is_empty
       (Q.note_offer witness_state (List.map ~f:Z.of_int [ 0; 1; 2 ])));
  check "the accumulated misses are readable"
    (List.equal Z.equal (Q.unoffered witness_state) [ Z.of_int 7 ]);
  Q.record_witness witness_state (Z.of_int 3);
  check "a witness inside the offer is not reported"
    (List.is_empty
       (Q.note_offer witness_state (List.map ~f:Z.of_int [ 3; 4 ])));
  Q.clear_witnesses witness_state;
  check "clearing forgets the misses too"
    (List.is_empty (Q.unoffered witness_state));

  Printf.printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
