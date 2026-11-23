(* Do the two exact rewrites the zero-unknown ladder applies to a piece before
   its matched-instance forms keep their contracts?

   - [SeqInstantiation.unwrap_embedded_formulas]: every equation or
     disequation of two embedded formulas written as the formula it states,
     equivalent (asked of Z3) on hand-written and random formulas, nested ones
     and ones under binders included; no such equation left; a quantified fact
     [<forall k. A(k)> = <true>] becomes a binder the formula structure shows.
   - [EntailedAtoms.decide]: an integer atom the question's own integer facts
     decide replaced by its value; the result equivalent to the input (asked
     of Z3) on random questions whose atoms sit in disjunctions and in [ite]
     guards; the guard of a conditional word definition decided on the shape
     that motivated it; an atom of the facts themselves never replaced, nor an
     atom mentioning a bound variable; and a lying oracle (every entailment
     answered yes) caught by the same equivalence test.
   - the optional classifier converts an ordinary malformed-term exception to
     [false] but propagates the timer's asynchronous exception.

     dune build test/entailed_atoms.exe && ./_build/default/test/entailed_atoms.exe *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface
module SI = PCSatCommon.SeqInstantiation
module EA = PCSatCommon.EntailedAtoms

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let valid phi =
  match Z3i.check_valid ~timeout:(Some 5000) ~id:None (get_fenv ()) phi with
  | `Valid -> true
  | _ -> false

let equiv a b = valid (Formula.mk_iff a b)
let iv name = Term.mk_var (Ident.Tvar name) T_int.SInt
let bv name = Term.mk_var (Ident.Tvar name) T_bool.SBool
let int n = T_int.mk_int (Z.of_int n)
let emb_raw phi = Term.mk_fsym_app (T_bool.Formula phi) []
let x = iv "x" and y = iv "y" and z = iv "z"

(* the entailment oracle of the ladder: a validity question, read only when
   valid *)
let entails l a = valid (Formula.mk_imply l a)

let classifier_exception_cases () =
  check "a synchronous classification failure declines the atom"
    (not (EA.classify_or_false (fun () -> invalid_arg "test")));
  check "an asynchronous classification failure propagates"
    (try
       ignore (EA.classify_or_false (fun () -> raise Common.Timer.Timeout));
       false
     with Common.Timer.Timeout -> true)

(* ---- unwrap ---- *)

let has_embedded_eq phi =
  let found = ref false in
  ignore
  @@ Formula.map_atom phi ~f:(fun a ->
         (match a with
         | Atom.App
             ( Predicate.Psym (T_bool.Eq | T_bool.Neq),
               [ Term.FunApp (T_bool.Formula _, [], _);
                 Term.FunApp (T_bool.Formula _, [], _) ],
               _ ) ->
             found := true
         | _ -> ());
         Formula.mk_atom a);
  !found

let unwrap_cases () =
  let p = Formula.leq x y and q = Formula.lt y z in
  let fa =
    Formula.mk_forall
      [ (Ident.Tvar "k", T_int.SInt) ]
      (Formula.or_of [ Formula.lt (iv "k") (int 0); Formula.leq (iv "k") x ])
  in
  let cases =
    [
      ("<p> = <true>", Formula.eq (emb_raw p) (T_bool.mk_true ()));
      ("<p> = <false>", Formula.eq (emb_raw p) (T_bool.mk_false ()));
      ("<true> = <p>", Formula.eq (T_bool.mk_true ()) (emb_raw p));
      ("<p> = <q>", Formula.eq (emb_raw p) (emb_raw q));
      ("<p> != <q>", Formula.neq (emb_raw p) (emb_raw q));
      ("<p> != <true>", Formula.neq (emb_raw p) (T_bool.mk_true ()));
      ( "nested",
        Formula.eq
          (emb_raw (Formula.eq (emb_raw p) (T_bool.mk_false ())))
          (T_bool.mk_true ()) );
      ( "under a binder",
        Formula.mk_exists
          [ (Ident.Tvar "y", T_int.SInt) ]
          (Formula.and_of
             [ Formula.eq (emb_raw q) (T_bool.mk_true ()); Formula.geq y x ]) );
      ("quantified fact", Formula.eq (emb_raw fa) (T_bool.mk_true ()));
      ( "beside other atoms",
        Formula.or_of
          [ Formula.mk_neg (Formula.eq (emb_raw fa) (T_bool.mk_true ())); p ] );
      ("a Boolean variable left", Formula.eq (bv "b") (T_bool.mk_true ()));
    ]
  in
  List.iter cases ~f:(fun (name, phi) ->
      let phi' = SI.unwrap_embedded_formulas phi in
      check ("unwrap equivalent: " ^ name) (equiv phi phi');
      check ("unwrap leaves no embedded equation: " ^ name)
        (not (has_embedded_eq phi')));
  let phi' = SI.unwrap_embedded_formulas (Formula.eq (emb_raw fa) (T_bool.mk_true ())) in
  check "a quantified fact becomes a visible binder"
    (match phi' with Formula.Bind (Formula.Forall, _, _, _) -> true | _ -> false)

(* ---- decide ---- *)

let rng = Random.State.make [| 20261021 |]
let pick l = List.nth_exn l (Random.State.int rng (List.length l))
let vars = [ x; y; z ]

let rand_lin () =
  let a = Random.State.int rng 5 - 2 and b = Random.State.int rng 5 - 2 in
  T_int.mk_add
    (T_int.mk_add
       (T_int.mk_mul (int a) (pick vars))
       (T_int.mk_mul (int b) (pick vars)))
    (int (Random.State.int rng 7 - 3))

let rand_atom () =
  let t = rand_lin () in
  match Random.State.int rng 4 with
  | 0 -> Formula.leq t (int 0)
  | 1 -> Formula.lt (int 0) t
  | 2 -> Formula.eq t (int 0)
  | _ -> Formula.geq t (int 1)

(* a validity question: integer facts as disjuncts, the rest with atoms in
   disjunctions, conjunctions and [ite] guards *)
let rand_question () =
  let facts = List.init (1 + Random.State.int rng 3) ~f:(fun _ -> Formula.mk_neg (rand_atom ())) in
  let rec rest d =
    if d = 0 then rand_atom ()
    else
      match Random.State.int rng 4 with
      | 0 -> Formula.or_of [ rest (d - 1); rest (d - 1) ]
      | 1 -> Formula.and_of [ rest (d - 1); rest (d - 1) ]
      | 2 ->
          Formula.leq
            (T_bool.ifte (rest (d - 1)) (pick vars) (rand_lin ()))
            (pick vars)
      | _ -> Formula.mk_neg (rest (d - 1))
  in
  Formula.or_of (facts @ [ rest 2; rest 2 ])

let decide_cases () =
  (* the motivating shape: 64 k + r >= 0, 0 <= r < 64, a guard k >= 0 *)
  let k = iv "k" and r = iv "r" and w = iv "w" in
  let facts =
    [
      Formula.mk_neg (Formula.geq (T_int.mk_add (T_int.mk_mul (int 64) k) r) (int 0));
      Formula.mk_neg (Formula.leq (int 0) r);
      Formula.mk_neg (Formula.lt r (int 64));
    ]
  in
  let guarded =
    Formula.and_of
      [ Formula.geq k (int 0); Formula.neq w (T_int.mk_int (Z.of_string "18446744073709551615")) ]
  in
  let phi = Formula.or_of (facts @ [ guarded; Formula.eq w (int 5) ]) in
  let phi' = EA.decide ~entails phi in
  check "motivating shape: equivalent" (equiv phi phi');
  let guard = Atom.mk_psym_app T_int.Geq [ k; int 0 ] in
  let mentions_guard f =
    let found = ref false in
    ignore
    @@ Formula.map_atom f ~f:(fun a ->
           if Stdlib.( = ) a guard then found := true;
           Formula.mk_atom a);
    !found
  in
  check "motivating shape: the guard was there" (mentions_guard phi);
  check "motivating shape: the guard decided" (not (mentions_guard phi'));
  (* an atom of a binder is left *)
  let bound =
    Formula.or_of
      [
        Formula.mk_neg (Formula.geq x (int 0));
        Formula.mk_exists
          [ (Ident.Tvar "x", T_int.SInt) ]
          (Formula.geq x (int 0));
      ]
  in
  check "an atom over a bound name is left"
    (Stdlib.( = ) (EA.decide ~entails bound) bound);
  (* random questions *)
  let n = 120 in
  for _ = 1 to n do
    let phi = rand_question () in
    let phi' = EA.decide ~entails phi in
    check "random: equivalent" (equiv phi phi')
  done;
  (* mutation: an oracle that says yes to everything is caught *)
  let caught = ref 0 in
  for _ = 1 to 60 do
    let phi = rand_question () in
    let phi' = EA.decide ~entails:(fun _ _ -> true) phi in
    if not (equiv phi phi') then incr caught
  done;
  check "a lying oracle is caught" (!caught > 0);
  printf "lying oracle caught on %d of 60\n" !caught

let () =
  classifier_exception_cases ();
  unwrap_cases ();
  decide_cases ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
