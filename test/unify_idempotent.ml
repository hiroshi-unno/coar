(* Is the unifier the resolution step uses a most general, IDEMPOTENT one?

   [Atom.unify] and [Term.unify] return a substitution that the resolution
   phase applies ONCE, simultaneously, to a clause, and that it hands on as the
   matcher of the atom it resolved.  Applied once, a substitution means what it
   should only if no variable it binds occurs in a term it binds to.

   Under a datatype constructor the arguments used to be unified independently
   and the per-argument answers merged, so a variable bound by one argument
   stayed free in another argument's answer.  Unifying the clause atom
   [P(mk(x, box(x)))] with the example atom [P(mk(1, T))] (T a parameter of
   the example) gave [x := 1, T := box(x)] where [T := box(1)] is meant.  The
   resolution phase then built its derived example from [T := box(x)], found
   [x] free there -- the resolvent no longer mentions it, so no model value
   reached it -- and turned it into a new parameter: the example claimed
   [not P(mk(1, box(y)))] for EVERY [y], while the clause refutes only [y = 1].
   Such an example asserts more than its derivation supports, which is how a
   satisfiable problem gets refuted.  The same independence made the unifier
   incomplete ([mk(x, x)] against [mk(1, y)] failed on the duplicate [x]).

   Each case below states two terms and checks: the answer exists (or not, as
   stated), it unifies the two, and it is idempotent.

   Build and run with
     dune build test/unify_idempotent.exe && ./_build/default/test/unify_idempotent.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let box_dt =
  let dt = Datatype.make "Box" [ Datatype.mk_dt "Box" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "box" ~sels:[ Datatype.mk_sel "unbox" T_int.SInt ])

let pair_dt =
  let dt = Datatype.make "Pair" [ Datatype.mk_dt "Pair" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "mk"
       ~sels:
         [ Datatype.mk_sel "fst" T_int.SInt;
           Datatype.mk_sel "snd" (T_dt.SDT box_dt) ])

let box t = T_dt.mk_cons box_dt "box" [ t ]
let mk a b = T_dt.mk_cons pair_dt "mk" [ a; b ]
let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let bvar n = Term.mk_var (Ident.Tvar n) (T_dt.SDT box_dt)
let int n = T_int.mk_int (Z.of_int n)

let idempotent theta =
  let dom = Map.key_set theta in
  Map.Poly.for_all theta ~f:(fun t -> Set.are_disjoint (Term.tvs_of t) dom)

(* syntactically equal after the substitution, or, for integer terms, equal
   up to the linear normal form (a solved arithmetic argument is equal to its
   counterpart in every model without being the same term) *)
let rec same_value u1 u2 =
  Stdlib.( = ) u1 u2
  || Term.is_int_sort (Term.sort_of u1)
     && Map.Poly.for_all
          (Normalizer.linear_int_monomials_of (Value.Int Z.one)
             (T_int.mk_sub u1 u2))
          ~f:(function Value.Int c -> Z.equal c Z.zero | _ -> false)
  ||
  match (u1, u2) with
  | Term.FunApp (f1, a1, _), Term.FunApp (f2, a2, _) ->
      Stdlib.( = ) f1 f2
      && List.length a1 = List.length a2
      && List.for_all2_exn a1 a2 ~f:same_value
  | _ -> false

let unifies theta t1 t2 =
  same_value (Term.subst theta t1) (Term.subst theta t2)

let show theta =
  String.concat ~sep:", "
  @@ List.map (Map.Poly.to_alist theta) ~f:(fun (x, t) ->
      Ident.name_of_tvar x ^ " := " ^ Term.str_of t)

let term_case name t1 t2 ~expect_some =
  match Term.unify Set.Poly.empty t1 t2 with
  | None -> check (name ^ ": no unifier") (not expect_some)
  | Some theta ->
      printf "     %s\n" (show theta);
      check (name ^ ": a unifier exists") expect_some;
      check (name ^ ": it unifies") (unifies theta t1 t2);
      check (name ^ ": it is idempotent") (idempotent theta)

let () =
  (* the shape met on a contributed benchmark: the clause repeats [x] across
     two constructor arguments, the example has a constant at one and a
     parameter over the whole other one *)
  term_case "mk(x, box(x)) ~ mk(1, T)"
    (mk (ivar "x") (box (ivar "x")))
    (mk (int 1) (bvar "T"))
    ~expect_some:true;
  (* the parameter on the clause side, the repeated variable on the
     example's: the unifier is symmetric in what it must achieve *)
  term_case "mk(1, T) ~ mk(x, box(x))"
    (mk (int 1) (bvar "T"))
    (mk (ivar "x") (box (ivar "x")))
    ~expect_some:true;
  (* a repeated variable met twice: complete now, it failed before *)
  term_case "mk(x, box(x)) ~ mk(1, box(y))"
    (mk (ivar "x") (box (ivar "x")))
    (mk (int 1) (box (ivar "y")))
    ~expect_some:true;
  (* two constants the repeated variable cannot both be *)
  term_case "mk(x, box(x)) ~ mk(1, box(2))"
    (mk (ivar "x") (box (ivar "x")))
    (mk (int 1) (box (int 2)))
    ~expect_some:false;
  (* a chain through three arguments of nested constructors *)
  term_case "mk(x, box(x)) ~ mk(y, box(3))"
    (mk (ivar "x") (box (ivar "x")))
    (mk (ivar "y") (box (int 3)))
    ~expect_some:true;
  (* a negated linear term, the spelling [-(1 - x)] a substitution leaves,
     against a constant, a variable and a constructor field: each is solved
     for [x] *)
  let negsub c x = T_int.mk_neg (T_int.mk_sub c x) in
  (* off by default: the negated term matches only itself *)
  Ast.LogicOld.unify_negated_linear := false;
  term_case "switch off: -(1 - x) ~ 0" (negsub (int 1) (ivar "x")) (int 0)
    ~expect_some:false;
  term_case "switch off: mk(-(1 - x), T) ~ mk(0, box(2))"
    (mk (negsub (int 1) (ivar "x")) (bvar "T"))
    (mk (int 0) (box (int 2)))
    ~expect_some:false;
  Ast.LogicOld.unify_negated_linear := true;
  term_case "-(1 - x) ~ 0" (negsub (int 1) (ivar "x")) (int 0)
    ~expect_some:true;
  term_case "y ~ -(1 - x)" (ivar "y") (negsub (int 1) (ivar "x"))
    ~expect_some:true;
  term_case "0 ~ -(1 - x)" (int 0) (negsub (int 1) (ivar "x"))
    ~expect_some:true;
  term_case "-(x - 1) ~ 4" (T_int.mk_neg (T_int.mk_sub (ivar "x") (int 1)))
    (int 4) ~expect_some:true;
  term_case "-(x + 1) ~ 4" (T_int.mk_neg (T_int.mk_add (ivar "x") (int 1)))
    (int 4) ~expect_some:true;
  term_case "-(2 + x) ~ 4" (T_int.mk_neg (T_int.mk_add (int 2) (ivar "x")))
    (int 4) ~expect_some:true;
  term_case "-x ~ 4" (T_int.mk_neg (ivar "x")) (int 4) ~expect_some:true;
  term_case "mk(-(1 - x), T) ~ mk(0, box(2))"
    (mk (negsub (int 1) (ivar "x")) (bvar "T"))
    (mk (int 0) (box (int 2)))
    ~expect_some:true;
  (* [x] on both sides is not solved *)
  term_case "-(1 - x) ~ x" (negsub (int 1) (ivar "x")) (ivar "x")
    ~expect_some:false;
  (* a bound variable is never solved for *)
  (match
     Term.unify
       (Set.Poly.singleton (Ident.Tvar "x"))
       (negsub (int 1) (ivar "x"))
       (int 0)
   with
  | None -> check "-(1 - x) ~ 0 with x bound: no unifier" true
  | Some _ -> check "-(1 - x) ~ 0 with x bound: no unifier" false);
  (* through an atom, as the resolution step calls it *)
  let p = Ident.Pvar "P" in
  let atm ts = Atom.mk_pvar_app p [ T_dt.SDT pair_dt ] ts in
  let a1 = atm [ mk (ivar "x") (box (ivar "x")) ]
  and a2 = atm [ mk (int 1) (bvar "T") ] in
  (match Atom.unify Set.Poly.empty a1 a2 with
  | None -> check "atom: a unifier exists" false
  | Some theta ->
      printf "     %s\n" (show theta);
      check "atom: it is idempotent" (idempotent theta);
      check "atom: T is bound to box(1)"
        (match Map.Poly.find theta (Ident.Tvar "T") with
        | Some t -> Stdlib.( = ) t (box (int 1))
        | None -> false));
  printf "unify_idempotent: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
