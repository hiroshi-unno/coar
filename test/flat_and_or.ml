(* Is a formula handed to Z3 with [Z3interface.set_flat_and_or] on the same
   formula as without it, and is its conversion linear on a long chain?

   With the switch on, a nest of conjunctions (disjunctions) becomes one
   n-ary [and] ([or]) over its operands, left to right.  Z3 flattens a
   binary nest itself when it asserts it, at every level of the nest, which
   on a chain nested to the left is quadratic in the chain's length.
   Compared here, on random formulas over Boolean and integer atoms with
   both connectives nested at random (and under negation, implication,
   equivalence and both quantifiers), and on left- and right-nested chains:
   (a) Z3 proves the two expressions equivalent;
   (b) not checked but counted: how often Z3's simplification of the two
       is the same expression (it is not always, since the simplifier
       orders gathered operands by when their terms were made), and how
       often a solver prints the two alike once each is asserted;
   (c) a left-nested chain of n atoms becomes one application of n
       arguments, an [or] nested in an [and] staying an argument of it;
   (d) a left-nested conjunction of 20,000 atoms is converted and asserted
       in under two seconds;
   (e) the scoped form [Z3interface.with_flat_and_or], which the Spacer
       backend's [flat_and_or] uses for its rules, makes the expression the
       process-wide switch makes (the same hash-consed term), leaves the
       switch off once it returns and once it raises, nests, and does not
       reach a conversion made in another domain while it is in force;
   (f) the threshold form [Z3interface.set_flat_long_and_or_min], which the
       PCSat field [z3.flat_long_and_or_min] sets: a formula with no nest of
       the threshold's length is the same hash-consed term as without it (500
       random formulas at 1000), every formula is equivalent at threshold 2,
       a chain one short of the threshold is the binary nest's term and one
       at it is one application, a nest of nests counts its leaves, and a
       chain of 20,000 over the threshold is asserted in under two seconds.

   Build and run with
     dune build test/flat_and_or.exe && ./_build/default/test/flat_and_or.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let rnd = Random.State.make [| 20261003 |]
let ivars = Array.init 3 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))
let bvars = Array.init 3 ~f:(fun i -> Ident.Tvar (sprintf "b%d" i))
let pick a = a.(Random.State.int rnd (Array.length a))

let atom () =
  match Random.State.int rnd 3 with
  | 0 -> Formula.of_bool_var (pick bvars)
  | 1 ->
      Formula.mk_atom
        (T_int.mk_leq
           (Term.mk_var (pick ivars) T_int.SInt)
           (T_int.mk_int (Z.of_int (Random.State.int rnd 4))))
  | _ ->
      Formula.mk_atom
        (T_bool.mk_eq
           (Term.mk_var (pick ivars) T_int.SInt)
           (Term.mk_var (pick ivars) T_int.SInt))

let rec gen depth =
  if depth <= 0 then atom ()
  else
    let sub () = gen (depth - 1) in
    match Random.State.int rnd 9 with
    | 0 | 1 | 2 -> Formula.mk_and (sub ()) (sub ())
    | 3 | 4 -> Formula.mk_or (sub ()) (sub ())
    | 5 -> Formula.mk_neg (sub ())
    | 6 -> Formula.mk_imply (sub ()) (sub ())
    | 7 ->
        if Random.State.bool rnd then
          Formula.mk_forall [ (pick ivars, T_int.SInt) ] (sub ())
        else Formula.mk_exists [ (pick ivars, T_int.SInt) ] (sub ())
    | _ -> atom ()

let chain mk n left =
  let atoms = List.init n ~f:(fun _ -> atom ()) in
  if left then List.reduce_exn atoms ~f:mk
  else List.reduce_exn (List.rev atoms) ~f:(fun a b -> mk b a)

let ctx = Z3.mk_context []

let convert flat phi =
  Zi.set_flat_and_or flat;
  let e = Zi.of_formula ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty phi in
  Zi.set_flat_and_or false;
  e

let equivalent e1 e2 =
  let s = Z3.Solver.mk_simple_solver ctx in
  Z3.Solver.add s [ Z3.Boolean.mk_not ctx (Z3.Boolean.mk_eq ctx e1 e2) ];
  match Z3.Solver.check s [] with Z3.Solver.UNSATISFIABLE -> true | _ -> false

(* how many pairs Z3's simplifier takes to the same expression: not all,
   since it orders the operands it gathers by when their terms were made,
   and the binary nest makes its intermediate applications in between *)
let same_simplified = ref 0

(* and how many a solver prints alike once each is asserted, which is the
   text a dump of the question shows *)
let same_text = ref 0

let compare_forms name phi =
  let e0 = convert false phi and e1 = convert true phi in
  check (name ^ " equivalent") (equivalent e0 e1);
  if Z3.Expr.equal (Z3.Expr.simplify e0 None) (Z3.Expr.simplify e1 None) then
    incr same_simplified;
  let text e =
    let s = Z3.Solver.mk_solver ctx None in
    Z3.Solver.add s [ e ];
    Z3.Solver.to_string s
  in
  if String.equal (text e0) (text e1) then incr same_text

let () =
  (* (a), (b) *)
  for i = 0 to 1499 do
    compare_forms (sprintf "random %d" i) (gen (1 + (i % 6)))
  done;
  List.iter [ 2; 3; 10; 200 ] ~f:(fun n ->
      List.iter [ true; false ] ~f:(fun left ->
          compare_forms
            (sprintf "and chain %d %b" n left)
            (chain Formula.mk_and n left);
          compare_forms
            (sprintf "or chain %d %b" n left)
            (chain Formula.mk_or n left)));
  (* (c) *)
  let c = chain Formula.mk_and 50 true in
  Zi.set_flat_and_or false;
  Zi.set_flat_long_and_or_min None;
  let outer : Zi.flat_connective_policy =
    { flat_and_or = false; flat_long_and_or_min = Some 64 }
  in
  let inner : Zi.flat_connective_policy =
    { flat_and_or = true; flat_long_and_or_min = None }
  in
  (try
     Zi.with_flat_connective_policy outer (fun () ->
         check "policy: outer flat-all is off" (not (Zi.flat_and_or_on ()));
         check "policy: outer long threshold is owned"
           (Option.equal Int.equal (Zi.flat_long_and_or_min_on ()) (Some 64));
         check "policy: inherited by child domain"
           (Domain.join
              (Domain.spawn (fun () ->
                   (not (Zi.flat_and_or_on ()))
                   && Option.equal Int.equal
                        (Zi.flat_long_and_or_min_on ()) (Some 64))));
         Zi.with_flat_connective_policy inner (fun () ->
             check "policy: nested flat-all is on" (Zi.flat_and_or_on ());
             check "policy: nested absent threshold is owned"
               (Option.is_none (Zi.flat_long_and_or_min_on ()));
             check "policy: nested value reaches conversion"
               (Z3.Expr.get_num_args (convert false c) = 50));
         check "policy: outer threshold restored"
           (Option.equal Int.equal (Zi.flat_long_and_or_min_on ()) (Some 64));
         raise Exit)
   with Exit -> ());
  check "policy: legacy flat-all fallback restored" (not (Zi.flat_and_or_on ()));
  check "policy: legacy threshold fallback restored"
    (Option.is_none (Zi.flat_long_and_or_min_on ()));
  check "left chain of 50 is one and of 50"
    (Z3.Expr.get_num_args (convert true c) = 50);
  let mixed =
    Formula.mk_and
      (Formula.mk_or (atom ()) (atom ()))
      (Formula.mk_and (atom ()) (atom ()))
  in
  let e = convert true mixed in
  check "an or below an and stays one argument" (Z3.Expr.get_num_args e = 3);
  (* (d) *)
  let big = chain Formula.mk_and 20_000 true in
  let start = Time_float.now () in
  let e = convert true big in
  let s = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add s [ e ];
  let secs =
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) start)
  in
  check
    (sprintf "20,000 conjuncts converted and asserted in %.2f s" secs)
    Float.(secs < 2.0);
  (* (e) *)
  let scoped phi =
    Zi.with_flat_and_or (fun () ->
        Zi.of_formula ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty phi)
  in
  let plain phi = convert false phi in
  for i = 0 to 199 do
    let phi = gen (1 + (i % 6)) in
    check
      (sprintf "scoped %d is the switch's expression" i)
      (Z3.Expr.equal (scoped phi) (convert true phi));
    check
      (sprintf "after scoped %d the plain expression" i)
      (Z3.Expr.equal (convert false phi) (plain phi))
  done;
  check "a scoped chain of 50 is one and of 50"
    (Z3.Expr.get_num_args (scoped c) = 50);
  check "outside the scope the chain stays binary"
    (Z3.Expr.get_num_args (plain c) = 2);
  (try
     Zi.with_flat_and_or (fun () ->
         ignore (scoped c);
         failwith "raised inside the scope")
   with Failure _ -> ());
  check "restored after a raise" (Z3.Expr.get_num_args (plain c) = 2);
  Zi.with_flat_and_or (fun () ->
      ignore (scoped c);
      check "still on after a nested scope returns"
        (Z3.Expr.get_num_args
           (Zi.of_formula ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty c)
        = 50);
      let other =
        Domain.join
          (Domain.spawn (fun () ->
               let ctx2 = Z3.mk_context [] in
               Z3.Expr.get_num_args
                 (Zi.of_formula ~id:None ctx2 [] [] Map.Poly.empty
                    Set.Poly.empty c)))
      in
      check "another domain converts as without the scope" (other = 2));
  (* (f) *)
  let with_min n f =
    Zi.set_flat_long_and_or_min n;
    Exn.protect ~f ~finally:(fun () -> Zi.set_flat_long_and_or_min None)
  in
  let conv phi =
    Zi.of_formula ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty phi
  in
  for i = 0 to 499 do
    let phi = gen (1 + (i % 6)) in
    let plain_e = conv phi in
    with_min (Some 1000) (fun () ->
        check
          (sprintf "random %d without a long nest is the same term" i)
          (Z3.Expr.equal (conv phi) plain_e));
    with_min (Some 2) (fun () ->
        check
          (sprintf "random %d at threshold 2 is equivalent" i)
          (equivalent (conv phi) plain_e))
  done;
  List.iter [ true; false ] ~f:(fun left ->
      let short = chain Formula.mk_and 63 left in
      let long = chain Formula.mk_or 64 left in
      let plain_short = conv short in
      with_min (Some 64) (fun () ->
          check
            (sprintf "a chain of 63 (left %b) is the binary nest's term" left)
            (Z3.Expr.equal (conv short) plain_short);
          check
            (sprintf "a chain of 64 (left %b) is one or of 64" left)
            (Z3.Expr.get_num_args (conv long) = 64)));
  (* a nest of nests counts its leaves: ten chains of 30 conjuncts conjoined
     is one and of 300, and a disjunction among them is one operand *)
  let nested =
    List.reduce_exn ~f:Formula.mk_and
      (List.init 10 ~f:(fun _ -> chain Formula.mk_and 30 true)
      @ [ Formula.mk_or (atom ()) (atom ()) ])
  in
  with_min (Some 300) (fun () ->
      check "ten nests of 30 and an or are one and of 301"
        (Z3.Expr.get_num_args (conv nested) = 301));
  with_min (Some 302) (fun () ->
      check "below the threshold the outer nest stays binary"
        (Z3.Expr.get_num_args (conv nested) = 2));
  check "unset after use" (Z3.Expr.get_num_args (conv c) = 2);
  let start = Time_float.now () in
  with_min (Some 1000) (fun () ->
      let s = Z3.Solver.mk_solver ctx None in
      Z3.Solver.add s [ conv big ]);
  let secs =
    Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) start)
  in
  check
    (sprintf "20,000 conjuncts over the threshold asserted in %.2f s" secs)
    Float.(secs < 2.0);
  printf
    "flat_and_or: %d ok, %d violations (%d pairs simplified alike, %d printed \
     alike)\n"
    !ok !bad !same_simplified !same_text;
  if !bad > 0 then exit 1
