(* Does a term survive the bridge between the two term representations?

   The first-order representation ([LogicOld]: parsers, frontends, printing,
   the solver interface) and the higher-order one ([Logic]: the constraint
   solver's candidates and templates) are converted into each other by
   [Logic.ExtTerm.of_old_*] and [to_old_*] thousands of times per run, and
   two functions are literally "convert, simplify, convert back", so they are
   only correct if the round trip is lossless.  Nothing else asserts it: a
   symbol added on one side only, or a rounding mode dropped on the way, gives
   a strictly weaker or stronger constraint and no exception.

   The property held here is  to_old (of_old t) = t  for terms, atoms and
   formulas built directly, one or more per theory the bridge carries --
   integers (each rounding mode of division and remainder), reals, booleans,
   bit-vectors, strings and regular expressions, sequences, tuples, references,
   arrays including [select]/[store]/constant arrays and an array lambda,
   datatypes (constructor, selector, tester), [ite], [case], an unknown
   predicate, an uninterpreted function, quantifiers and [let] -- each in term,
   atom and formula position where the position is meaningful -- and the
   shapes a synthesised ranking has when a strategy check substitutes it
   (pieces, a lexicographic decrease, the template's [case] selector, a union,
   the integer/real casts), both round-tripped and substituted for their key
   as a lambda on the higher-order side.  Equality is
   structural and ignores the [info] annotations; it is written here because
   neither representation derives one, and polymorphic equality is used only
   on symbols and sorts, none of which in this test holds a Base set or map
   (were one to, the comparison raises rather than answering wrongly).

   The direction  of_old (to_old n) = n  is checked on the images and on two
   higher-order terms outside the image, whose expected result is stated.

   [to_old_*] takes two sort environments of the same type, the unknowns'
   ([exi_senv]) and the ordinary variables' ([uni_senv]), so swapping them
   type-checks; a case asserts that the swap is DETECTED on an unknown applied
   to a bound variable, which pins the convention.

   Two departures from exact equality are by design and checked in their
   weaker form: a binder over several variables comes back as nested
   single-variable binders (the higher-order side binds one variable per
   node), so the original is compared after splitting and Z3 is asked that the
   two are equivalent; and a beta-redex on the higher-order side is reduced by
   the conversion.

   A case that fails for a reason recorded in its entry is a KNOWN failure: it
   is printed with its reason and does not fail the run.

   Build and run with
     dune build test/logic_bridge_roundtrip.exe && ./_build/default/test/logic_bridge_roundtrip.exe *)

open Core
open Ast
open Ast.LogicOld
module E = Logic.ExtTerm

(* ---------------------------------------------------------------------- *)
(* structural equality, info ignored                                        *)

(* Polymorphic equality on a symbol or sort: none of the ones built here
   holds a closure or a Base collection, and if one did the comparison would
   raise [Invalid_argument], which is reported as a failure. *)
let poly_eq a b = try Stdlib.( = ) a b with Invalid_argument _ -> false

let rec eq_term t1 t2 =
  match (t1, t2) with
  | Term.Var (x1, s1, _), Term.Var (x2, s2, _) -> poly_eq x1 x2 && poly_eq s1 s2
  | ( Term.FunApp (T_bool.Formula p1, a1, _),
      Term.FunApp (T_bool.Formula p2, a2, _) ) ->
      eq_fml p1 p2 && eq_terms a1 a2
  | Term.FunApp (T_bool.Formula _, _, _), _
  | _, Term.FunApp (T_bool.Formula _, _, _) ->
      false
  | Term.FunApp (f1, a1, _), Term.FunApp (f2, a2, _) ->
      poly_eq f1 f2 && eq_terms a1 a2
  | Term.LetTerm (x1, s1, d1, b1, _), Term.LetTerm (x2, s2, d2, b2, _) ->
      poly_eq x1 x2 && poly_eq s1 s2 && eq_term d1 d2 && eq_term b1 b2
  | _ -> false

and eq_terms a1 a2 =
  match List.for_all2 a1 a2 ~f:eq_term with
  | List.Or_unequal_lengths.Ok b -> b
  | Unequal_lengths -> false

and eq_atom a1 a2 =
  match (a1, a2) with
  | Atom.True _, Atom.True _ | Atom.False _, Atom.False _ -> true
  | Atom.App (p1, ts1, _), Atom.App (p2, ts2, _) ->
      poly_eq p1 p2 && eq_terms ts1 ts2
  | _ -> false

and eq_fml p1 p2 =
  match (p1, p2) with
  | Formula.Atom (a1, _), Formula.Atom (a2, _) -> eq_atom a1 a2
  | Formula.UnaryOp (o1, q1, _), Formula.UnaryOp (o2, q2, _) ->
      poly_eq o1 o2 && eq_fml q1 q2
  | Formula.BinaryOp (o1, l1, r1, _), Formula.BinaryOp (o2, l2, r2, _) ->
      poly_eq o1 o2 && eq_fml l1 l2 && eq_fml r1 r2
  | Formula.Bind (b1, e1, q1, _), Formula.Bind (b2, e2, q2, _) ->
      poly_eq b1 b2 && poly_eq e1 e2 && eq_fml q1 q2
  | ( Formula.LetFormula (x1, s1, d1, b1, _),
      Formula.LetFormula (x2, s2, d2, b2, _) ) ->
      poly_eq x1 x2 && poly_eq s1 s2 && eq_term d1 d2 && eq_fml b1 b2
  | _ -> false

(* the higher-order side, also ignoring info *)
let rec eq_new (t1 : Logic.term) (t2 : Logic.term) =
  match (t1, t2) with
  | Logic.Var (x1, _), Logic.Var (x2, _) -> poly_eq x1 x2
  | Logic.Con (c1, _), Logic.Con (c2, _) -> poly_eq c1 c2
  | Logic.App (f1, a1, _), Logic.App (f2, a2, _) -> eq_new f1 f2 && eq_new a1 a2
  | Logic.Bin (b1, x1, s1, t1, _), Logic.Bin (b2, x2, s2, t2, _) ->
      poly_eq b1 b2 && poly_eq x1 x2 && poly_eq s1 s2 && eq_new t1 t2
  | Logic.Let (x1, s1, d1, b1, _), Logic.Let (x2, s2, d2, b2, _) ->
      poly_eq x1 x2 && poly_eq s1 s2 && eq_new d1 d2 && eq_new b1 b2
  | Logic.TyApp (t1, s1, _), Logic.TyApp (t2, s2, _) ->
      eq_new t1 t2 && poly_eq s1 s2
  | Logic.TyLam (v1, t1, _), Logic.TyLam (v2, t2, _) ->
      poly_eq v1 v2 && eq_new t1 t2
  | _ -> false

(* the documented normalisation: a binder over several variables is split *)
let rec split_binders = function
  | Formula.Bind (b, (_ :: _ :: _ as senv), body, info) ->
      List.fold_right senv ~init:(split_binders body) ~f:(fun bnd acc ->
          Formula.mk_bind ~info b [ bnd ] acc)
  | Formula.Bind (b, senv, body, info) ->
      Formula.mk_bind ~info b senv (split_binders body)
  | Formula.UnaryOp (o, q, info) -> Formula.mk_unop ~info o (split_binders q)
  | Formula.BinaryOp (o, l, r, info) ->
      Formula.mk_binop ~info o (split_binders l) (split_binders r)
  | Formula.LetFormula (x, s, d, b, info) ->
      Formula.mk_let_formula ~info x s d (split_binders b)
  | phi -> phi

(* ---------------------------------------------------------------------- *)
(* reporting                                                                *)

let ok = ref 0
let bad = ref 0
let known = ref 0

(* The printers are diagnostics and do not cover every symbol either side
   has, so a case's input and output are printed only when it fails, and a
   printer that raises is reported as such instead of failing the case. *)
let show pr v =
  try pr v with exn -> sprintf "<unprintable: %s>" (Exn.to_string exn)

(* [known]: the reason a failure is expected; such a case does not fail the
   run, and one that unexpectedly passes is reported so the entry is removed *)
let report ?known:reason name passed ~input ~output =
  match (passed, reason) with
  | true, None ->
      incr ok;
      printf "ok    %s\n" name
  | true, Some r ->
      incr ok;
      printf "ok    %s  (listed as a known failure -- %s -- and now passes)\n"
        name r
  | false, None ->
      incr bad;
      printf "FAIL  %s\n      input:  %s\n      output: %s\n" name (input ())
        (output ())
  | false, Some r ->
      incr known;
      printf "known %s  (%s)\n      input:  %s\n      output: %s\n" name r
        (input ()) (output ())

(* a conversion that raises is a failed case, with the input printed *)
let guard name ?known ~input f =
  try f ()
  with exn ->
    report ?known name false ~input ~output:(fun () ->
        "raised " ^ Exn.to_string exn)

(* ---------------------------------------------------------------------- *)
(* the vocabulary                                                           *)

let tv n = Ident.Tvar n
let i n = T_int.mk_int (Z.of_int n)
let real q = T_real.mk_real (Q.of_int q)
let x = Term.mk_var (tv "x") T_int.SInt
let y = Term.mk_var (tv "y") T_int.SInt
let r = Term.mk_var (tv "r") T_real.SReal
let b = Term.mk_var (tv "b") T_bool.SBool
let bv8 = T_bv.SBV (Some 8)
let v = Term.mk_var (tv "v") bv8
let w = Term.mk_var (tv "w") bv8
let str = Term.mk_var (tv "str") T_string.SString
let int_seq = T_seq.SSeq T_int.SInt
let s = Term.mk_var (tv "s") int_seq
let arr_sort = T_array.SArray (T_int.SInt, T_int.SInt)
let a = Term.mk_var (tv "a") arr_sort
let tup_sort = T_tuple.STuple [ T_int.SInt; T_bool.SBool ]
let tp = Term.mk_var (tv "tp") tup_sort
let ref_sort = T_ref.SRef T_int.SInt
let rf = Term.mk_var (tv "rf") ref_sort
let us = T_dt.SUS ("U", [])
let u = Term.mk_var (tv "u") us
let svar = Ident.Svar "num"
let n1 = Term.mk_var (tv "n1") (Sort.SVar svar)
let n2 = Term.mk_var (tv "n2") (Sort.SVar svar)

(* a list of integers, built the way a front end builds one *)
let list_dt =
  let dt = Datatype.make "IList" [ Datatype.mk_dt "IList" [] ] Datatype.FDt in
  let nil = Datatype.mk_cons "inil" in
  let cons =
    Datatype.mk_cons "icons"
      ~sels:
        [ Datatype.mk_sel "ihd" T_int.SInt; Datatype.mk_insel "itl" "IList" [] ]
  in
  Datatype.add_cons (Datatype.add_cons dt nil) cons

let list_sort = T_dt.SDT list_dt
let l = Term.mk_var (tv "l") list_sort
let fsym f args = Term.mk_fsym_app f args
let bterm phi = T_bool.of_formula phi
let atomf at = Formula.mk_atom at
let gt t1 t2 = Atom.mk_psym_app T_int.Gt [ t1; t2 ]
let eq t1 t2 = Atom.mk_psym_app T_bool.Eq [ t1; t2 ]
let p_app t = Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ t ]
let f_app t = Term.mk_fvar_app (tv "f") [ T_int.SInt ] T_int.SInt [ t ]

(* the environments [to_old_*] reads variable sorts from *)
let uni_old =
  [
    ("x", T_int.SInt);
    ("y", T_int.SInt);
    ("r", T_real.SReal);
    ("b", T_bool.SBool);
    ("v", bv8);
    ("w", bv8);
    ("str", T_string.SString);
    ("s", int_seq);
    ("a", arr_sort);
    ("tp", tup_sort);
    ("rf", ref_sort);
    ("u", us);
    ("l", list_sort);
    ("n1", Sort.SVar svar);
    ("n2", Sort.SVar svar);
    ("f", Sort.mk_arrow T_int.SInt T_int.SInt);
  ]

let uni_senv =
  Map.Poly.of_alist_exn
  @@ List.map uni_old ~f:(fun (n, srt) -> (tv n, E.of_old_sort srt))

let exi_senv =
  Map.Poly.singleton (tv "P")
    (E.of_old_sort (Sort.mk_arrow T_int.SInt T_bool.SBool))

(* ---------------------------------------------------------------------- *)
(* cases                                                                    *)

let modes = Value.[ Euclidean; Truncated; Flooring; Ceiling ]

let str_of_mode = function
  | Value.Euclidean -> "Euclidean"
  | Value.Truncated -> "Truncated"
  | Value.Flooring -> "Flooring"
  | Value.Ceiling -> "Ceiling"

(* terms, each with a name; every one is also used in atom and formula
   position below, through an equation with itself *)
let terms : (string * Term.t) list =
  [
    ("int literal", i 3);
    ("negative int literal", i (-7));
    ("int add", fsym T_int.Add [ x; i 1 ]);
    ("int sub", fsym T_int.Sub [ x; y ]);
    ("int mul", fsym T_int.Mul [ i 2; y ]);
    ("int neg", fsym T_int.Neg [ x ]);
    ("int abs", fsym T_int.Abs [ x ]);
    ("int power", fsym T_int.Power [ x; i 2 ]);
  ]
  @ List.concat_map modes ~f:(fun m ->
      [
        ("div " ^ str_of_mode m, fsym (T_int.Div m) [ x; i (-3) ]);
        ("rem " ^ str_of_mode m, fsym (T_int.Rem m) [ x; y ]);
      ])
  @ [
      ("real literal", real 5);
      ("real add", fsym T_real.RAdd [ r; real 1 ]);
      ("real mul", fsym T_real.RMul [ r; r ]);
      ("real div", fsym T_real.RDiv [ r; real 2 ]);
      ("real neg", fsym T_real.RNeg [ r ]);
      ("int to real", fsym T_irb.IntToReal [ x ]);
      ("real to int", fsym T_irb.RealToInt [ r ]);
      ("bool variable", b);
      ("true", T_bool.mk_true ());
      ("bool term of a comparison", bterm (atomf (gt x y)));
      ("ite int", T_bool.mk_if_then_else (bterm (atomf (gt x y))) x y);
      ("ite bool", T_bool.mk_if_then_else b (bterm (atomf (gt x y))) b);
      ("case", T_int.mk_case 2 x [ y; i 0 ]);
      ("bv literal", fsym (T_bv.BVNum (Some 8, Z.of_int 5)) []);
      ("bv add", fsym (T_bv.BVAdd (Some 8)) [ v; w ]);
      ("bv udiv", fsym (T_bv.BVDiv (Some 8, Some false)) [ v; w ]);
      ("bv srem", fsym (T_bv.BVRem (Some 8, Some true)) [ v; w ]);
      ("bv extract", fsym (T_bv.BVEXTRACT (Some 8, 3, 0)) [ v ]);
      ("bv concat", fsym (T_bv.BVCONCAT (Some 8, Some 8)) [ v; w ]);
      ("bv to int", fsym (T_irb.BVToInt (Some 8, Some true)) [ v ]);
      ("int to bv", fsym (T_irb.IntToBV (Some 8)) [ x ]);
      ("string constant", T_string.make "abc");
      ("seq len", fsym (T_seq.SqLen T_int.SInt) [ s ]);
      ("seq nth", fsym (T_seq.SqNth T_int.SInt) [ s; x ]);
      ( "seq concat of unit",
        fsym (T_seq.SqConcat T_int.SInt)
          [ s; fsym (T_seq.SqUnit T_int.SInt) [ x ] ] );
      ("seq empty", fsym (T_seq.SqEmpty T_int.SInt) []);
      ( "tuple cons",
        fsym (T_tuple.TupleCons [ T_int.SInt; T_bool.SBool ]) [ x; b ] );
      ( "tuple sel",
        fsym (T_tuple.TupleSel ([ T_int.SInt; T_bool.SBool ], 0)) [ tp ] );
      ("ref", fsym (T_ref.Ref T_int.SInt) [ x ]);
      ("deref", fsym (T_ref.Deref T_int.SInt) [ rf ]);
      ("select", T_array.mk_select T_int.SInt T_int.SInt a x);
      ("store", T_array.mk_store T_int.SInt T_int.SInt a x y);
      ("const array", T_array.mk_const_array T_int.SInt T_int.SInt (i 0));
      ( "array lambda",
        T_array.mk_lambda
          (tv "k", T_int.SInt)
          T_int.SInt
          (T_bool.mk_if_then_else
             (bterm (atomf (gt (Term.mk_var (tv "k") T_int.SInt) x)))
             (Term.mk_var (tv "k") T_int.SInt)
             y) );
      ( "select of an array lambda",
        T_array.mk_select T_int.SInt T_int.SInt
          (T_array.mk_lambda
             (tv "k", T_int.SInt)
             T_int.SInt
             (fsym T_int.Add [ Term.mk_var (tv "k") T_int.SInt; i 1 ]))
          (i 3) );
      ("datatype nil", T_dt.mk_cons list_dt "inil" []);
      ("datatype cons", T_dt.mk_cons list_dt "icons" [ x; l ]);
      ("datatype selector (element)", T_dt.mk_sel list_dt "ihd" l);
      ("datatype selector (recursive)", T_dt.mk_sel list_dt "itl" l);
      ("uninterpreted sort variable", u);
      ("uninterpreted function", f_app (fsym T_int.Add [ x; i 1 ]));
      ("unknown as a bool term", bterm (atomf (p_app x)));
      ( "let term",
        Term.mk_let_term (tv "z") T_int.SInt
          (fsym T_int.Add [ x; i 1 ])
          (fsym T_int.Mul [ Term.mk_var (tv "z") T_int.SInt; y ]) );
    ]

(* atoms that are not an equation of a term with itself *)
let atoms : (string * Atom.t) list =
  [
    ("true atom", Atom.mk_true ());
    ("false atom", Atom.mk_false ());
    ("int leq", Atom.mk_psym_app T_int.Leq [ x; y ]);
    ("int lt", Atom.mk_psym_app T_int.Lt [ x; i 0 ]);
    ("pdiv", Atom.mk_psym_app T_int.PDiv [ i 3; x ]);
    ("not pdiv", Atom.mk_psym_app T_int.NotPDiv [ i 3; x ]);
    ("real leq", Atom.mk_psym_app T_real.RLeq [ r; real 0 ]);
    ("real gt", Atom.mk_psym_app T_real.RGt [ r; real 0 ]);
    ("is int", Atom.mk_psym_app T_irb.IsInt [ r ]);
    ("bv signed lt", Atom.mk_psym_app (T_bv.BVLt (Some 8, Some true)) [ v; w ]);
    ( "bv unsigned geq",
      Atom.mk_psym_app (T_bv.BVGeq (Some 8, Some false)) [ v; w ] );
    ("neq", Atom.mk_psym_app T_bool.Neq [ x; y ]);
    ("bool variable as an atom", Atom.of_bool_term b);
    ("tester", T_dt.mk_is_cons list_dt "icons" l);
    ("negated tester", T_dt.mk_is_not_cons list_dt "inil" l);
    ( "is tuple",
      Atom.mk_psym_app (T_tuple.IsTuple [ T_int.SInt; T_bool.SBool ]) [ tp ] );
    ( "string in regex",
      Atom.mk_psym_app T_regex.StrInRegExp
        [ str; fsym T_regex.RegStr [ T_string.make "ab" ] ] );
    ("unknown predicate", p_app (fsym T_int.Add [ x; i 1 ]));
    ( "select of a bool array",
      Atom.of_bool_term
        (T_array.mk_select T_int.SInt T_bool.SBool
           (T_array.mk_const_array T_int.SInt T_bool.SBool (T_bool.mk_true ()))
           x) );
    ("polymorphic numeric leq", Atom.mk_psym_app (T_num.NLeq svar) [ n1; n2 ]);
  ]

(* formulas beyond the atoms' own formula position *)
let formulas : (string * Formula.t) list =
  let xy = atomf (gt x y) and pb = atomf (p_app x) in
  [
    ("not", Formula.mk_unop Formula.Not xy);
    ("and", Formula.mk_binop Formula.And xy pb);
    ("or", Formula.mk_binop Formula.Or xy (atomf (Atom.mk_false ())));
    ("imply", Formula.mk_binop Formula.Imply pb xy);
    ("iff", Formula.mk_binop Formula.Iff pb xy);
    ("xor", Formula.mk_binop Formula.Xor pb xy);
    ( "forall",
      Formula.mk_forall
        [ (tv "z", T_int.SInt) ]
        (atomf (gt (Term.mk_var (tv "z") T_int.SInt) x)) );
    ( "exists over a real",
      Formula.mk_exists
        [ (tv "q", T_real.SReal) ]
        (atomf
           (Atom.mk_psym_app T_real.RLt
              [ Term.mk_var (tv "q") T_real.SReal; r ])) );
    ( "forall shadowing a free variable at another sort",
      Formula.mk_forall
        [ (tv "x", T_real.SReal) ]
        (atomf
           (Atom.mk_psym_app T_real.RGeq
              [ Term.mk_var (tv "x") T_real.SReal; r ])) );
    ( "unknown applied to a bound variable",
      Formula.mk_forall
        [ (tv "z", T_int.SInt) ]
        (atomf (p_app (Term.mk_var (tv "z") T_int.SInt))) );
    ( "forall over a datatype",
      Formula.mk_forall
        [ (tv "m", list_sort) ]
        (atomf
           (T_dt.mk_is_cons list_dt "inil" (Term.mk_var (tv "m") list_sort))) );
    ( "let formula",
      Formula.mk_let_formula (tv "z") T_int.SInt
        (fsym T_int.Add [ x; i 1 ])
        (atomf (gt (Term.mk_var (tv "z") T_int.SInt) y)) );
    ( "polymorphic numeric leq under a negation",
      Formula.mk_unop Formula.Not
        (atomf (Atom.mk_psym_app (T_num.NLeq svar) [ n1; n2 ])) );
  ]

(* ---------------------------------------------------------------------- *)
(* the checks                                                               *)

(* [known] carries the reason for a case expected to fail, keyed by name *)
let known_reasons : (string * string) list =
  (* the atom entry point used to drop a comparison's sort when it was a
     sort variable and return the integer comparison, while the formula entry
     point kept it; "atom: polymorphic numeric leq" pins that the two agree *)
  []

let known_of name = List.Assoc.find known_reasons ~equal:String.equal name

let round_term name t =
  let name = "term: " ^ name in
  guard name ?known:(known_of name)
    ~input:(fun () -> show Term.str_of t)
    (fun () ->
      let n = E.of_old_term t in
      let t' = E.to_old_trm exi_senv uni_senv n in
      report ?known:(known_of name) name (eq_term t t')
        ~input:(fun () -> show Term.str_of t)
        ~output:(fun () -> show Term.str_of t');
      (* the other direction, on the image *)
      guard ("new->old->new " ^ name) ~input:(fun () -> show E.str_of n)
      @@ fun () ->
      let n' = E.of_old_term t' in
      report ("new->old->new " ^ name) (eq_new n n')
        ~input:(fun () -> show E.str_of n)
        ~output:(fun () -> show E.str_of n'))

let round_atom name at =
  let name = "atom: " ^ name in
  guard name ?known:(known_of name)
    ~input:(fun () -> show Atom.str_of at)
    (fun () ->
      let n = E.of_old_atom at in
      let at' = E.to_old_atm exi_senv uni_senv n in
      report ?known:(known_of name) name (eq_atom at at')
        ~input:(fun () -> show Atom.str_of at)
        ~output:(fun () -> show Atom.str_of at'))

let round_fml name phi =
  let name = "formula: " ^ name in
  guard name ?known:(known_of name)
    ~input:(fun () -> show Formula.str_of phi)
    (fun () ->
      let n = E.of_old_formula phi in
      let phi' = E.to_old_fml exi_senv uni_senv n in
      report ?known:(known_of name) name (eq_fml phi phi')
        ~input:(fun () -> show Formula.str_of phi)
        ~output:(fun () -> show Formula.str_of phi');
      guard ("new->old->new " ^ name) ~input:(fun () -> show E.str_of n)
      @@ fun () ->
      let n' = E.of_old_formula phi' in
      report ("new->old->new " ^ name) (eq_new n n')
        ~input:(fun () -> show E.str_of n)
        ~output:(fun () -> show E.str_of n'))

let sorts : (string * Sort.t) list =
  [
    ("int", T_int.SInt);
    ("real", T_real.SReal);
    ("bool", T_bool.SBool);
    ("bv8", bv8);
    ("string", T_string.SString);
    ("regex", T_regex.SRegEx);
    ("seq", int_seq);
    ("array", arr_sort);
    ("tuple", tup_sort);
    ("ref", ref_sort);
    ("uninterpreted", us);
    ("datatype", list_sort);
    ("sort variable", Sort.SVar svar);
    ("arrow", Sort.mk_arrow T_int.SInt T_bool.SBool);
  ]

let () =
  let embedded = Formula.mk_true () in
  let nullary = T_bool.of_formula embedded in
  report "nullary formula term converts positively"
    (eq_fml embedded (Formula.of_bool_term nullary))
    ~input:(fun () -> "true") ~output:(fun () -> "converted");
  report "nullary formula term converts negatively"
    (eq_fml (Formula.negate embedded) (Formula.of_neg_bool_term nullary))
    ~input:(fun () -> "true") ~output:(fun () -> "converted");
  let applied = Term.mk_fsym_app (T_bool.Formula embedded) [ x ] in
  let rejects f =
    match f applied with
    | _ -> false
    | exception Invalid_argument _ -> true
  in
  report "applied formula term is rejected positively"
    (rejects Formula.of_bool_term)
    ~input:(fun () -> "formula term with one argument")
    ~output:(fun () -> "accepted");
  report "applied formula term is rejected negatively"
    (rejects Formula.of_neg_bool_term)
    ~input:(fun () -> "formula term with one argument")
    ~output:(fun () -> "accepted");
  List.iter sorts ~f:(fun (name, srt) ->
      let name = "sort: " ^ name in
      guard name
        ~input:(fun () -> show Term.str_of_sort srt)
        (fun () ->
          let srt' = E.to_old_sort (E.of_old_sort srt) in
          report name (poly_eq srt srt')
            ~input:(fun () -> show Term.str_of_sort srt)
            ~output:(fun () -> show Term.str_of_sort srt')));
  (* a datatype alias is a sort the old side has and the bridge refuses *)
  guard "sort: datatype alias"
    ~input:(fun () -> "SDT (alias of int)")
    ~known:
      "an alias datatype has no counterpart on the higher-order side; the \
       conversion refuses it with an assertion rather than converting it \
       wrongly"
    (fun () ->
      let alias = T_dt.SDT (Datatype.mk_alias "Alias" T_int.SInt) in
      let alias' = E.to_old_sort (E.of_old_sort alias) in
      report "sort: datatype alias" (poly_eq alias alias')
        ~input:(fun () -> show Term.str_of_sort alias)
        ~output:(fun () -> show Term.str_of_sort alias'));
  List.iter terms ~f:(fun (name, t) ->
      round_term name t;
      (* the same term in atom and formula position *)
      round_atom ("equation of " ^ name) (eq t t);
      round_fml ("equation of " ^ name) (atomf (eq t t)));
  List.iter atoms ~f:(fun (name, at) ->
      round_atom name at;
      round_fml ("atom " ^ name) (atomf at));
  List.iter formulas ~f:(fun (name, phi) -> round_fml name phi);
  (* a binder over two variables comes back split; compare after splitting,
     and ask Z3 that the two are the same formula *)
  (let name = "formula: forall over two variables (split, and Z3-equivalent)" in
   guard name
     ~input:(fun () -> "(the case above)")
     (fun () ->
       let z = Term.mk_var (tv "z") T_int.SInt
       and z2 = Term.mk_var (tv "z2") T_int.SInt in
       let phi =
         Formula.mk_forall
           [ (tv "z", T_int.SInt); (tv "z2", T_int.SInt) ]
           (Formula.mk_binop Formula.Or
              (atomf (gt z z2))
              (atomf
                 (Atom.mk_psym_app T_int.Leq [ z; fsym T_int.Add [ z2; x ] ])))
       in
       let phi' = E.to_old_fml exi_senv uni_senv (E.of_old_formula phi) in
       let same_shape = eq_fml (split_binders phi) phi' in
       let equivalent =
         match
           Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty
             [ Formula.mk_neg (Formula.mk_iff phi phi') ]
         with
         | `Unsat -> true
         | _ -> false
       in
       report name (same_shape && equivalent)
         ~input:(fun () -> show Formula.str_of phi)
         ~output:(fun () -> show Formula.str_of phi')));
  (* higher-order terms outside the image: a beta-redex is reduced *)
  (let name = "new->old: a beta-redex is reduced" in
   guard name
     ~input:(fun () -> "(the case above)")
     (fun () ->
       let redex =
         E.mk_app
           (E.mk_bind Logic.Lambda (tv "q") (E.of_old_sort T_int.SInt)
              (E.mk_apps (E.mk_add ()) [ E.mk_var (tv "q"); E.mk_int Z.one ]))
           (E.mk_var (tv "x"))
       in
       let t' = E.to_old_trm exi_senv uni_senv redex in
       let expected = fsym T_int.Add [ x; i 1 ] in
       report name (eq_term t' expected)
         ~input:(fun () -> show E.str_of redex)
         ~output:(fun () -> show Term.str_of t')));
  (let name = "new->old: a predicate-valued beta-redex in formula position" in
   guard name
     ~input:(fun () -> "(the case above)")
     (fun () ->
       let redex =
         E.mk_app
           (E.mk_bind Logic.Lambda (tv "q") (E.of_old_sort T_int.SInt)
              (E.mk_apps (E.mk_var (tv "P")) [ E.mk_var (tv "q") ]))
           (E.mk_var (tv "y"))
       in
       let phi' = E.to_old_fml exi_senv uni_senv redex in
       report name
         (eq_fml phi' (atomf (p_app y)))
         ~input:(fun () -> show E.str_of redex)
         ~output:(fun () -> show Formula.str_of phi')));
  (* the argument order of [to_old_*]: exchanging the two environments must be
     visible on an unknown applied to a bound variable, or a refactor could
     invert the convention silently *)
  (let name = "swapped environments are detected" in
   guard name
     ~input:(fun () -> "(the case above)")
     (fun () ->
       let phi =
         Formula.mk_forall
           [ (tv "z", T_int.SInt) ]
           (atomf (p_app (Term.mk_var (tv "z") T_int.SInt)))
       in
       let n = E.of_old_formula phi in
       let right = E.to_old_fml exi_senv uni_senv n in
       let swapped = E.to_old_fml uni_senv exi_senv n in
       report name
         (eq_fml phi right && not (eq_fml phi swapped))
         ~input:(fun () -> show Formula.str_of phi)
         ~output:(fun () -> show Formula.str_of swapped)));
  (* Rankings, the shape a strategy check substitutes: a relation over a copy
     [a1, a2] and a state [b1, b2], a disjunction over pieces of a
     discriminator and, for every piece of the state, an implication to a
     lexicographic decrease; every rank term wrapped in the template's [case]
     selector; a union of two such relations; integer, real and integer
     coordinates ranked over the reals through the two casts.  Each must
     survive the round trip exactly, and substituting it for its key on the
     higher-order side -- a lambda applied to a copy and to a call's argument
     terms -- must give what substituting it on the first-order side gives. *)
  (let va n srt = Term.mk_var (tv n) srt in
   let rank_case sel branches = T_int.mk_case (List.length branches) sel branches in
   let lex ns zero rx ry =
     (* two components, the second guarded by the first not increasing *)
     Formula.or_of
       [
         Formula.and_of
           [
             Formula.mk_atom (T_irb.geq_of ns (List.nth_exn rx 0) zero);
             T_irb.gt_of ns (List.nth_exn rx 0) (List.nth_exn ry 0);
           ];
         Formula.and_of
           [
             Formula.mk_atom (T_irb.geq_of ns (List.nth_exn rx 1) zero);
             T_irb.gt_of ns (List.nth_exn rx 1) (List.nth_exn ry 1);
             Formula.or_of
               [
                 Formula.and_of
                   [
                     T_irb.gt_of ns zero (List.nth_exn rx 0);
                     T_irb.gt_of ns zero (List.nth_exn ry 0);
                   ];
                 Formula.mk_atom
                   (T_irb.geq_of ns (List.nth_exn rx 0) (List.nth_exn ry 0));
               ];
           ];
       ]
   in
   (* one ranking over coordinate sort [cs] ranked in [ns], coefficient
      constants from [c], selector [sel] *)
   let ranking cs ns c sel =
     let a1 = va "a1" cs and a2 = va "a2" cs and b1 = va "b1" cs and b2 = va "b2" cs in
     let zero = T_irb.zero_of ns in
     let aff r vs =
       T_irb.affine_exp_of ns r (List.map vs ~f:(fun v -> (v, cs)))
     in
     let side v1 v2 =
       [
         rank_case sel
           [ aff [| c 1; c (-1); c 2; c 0 |] [ v1; v2 ];
             T_irb.cast (cs, ns) (T_irb.sub_of cs v1 v2) ];
         rank_case sel [ aff [| c 0; c 0; c 1; c 0 |] [ v1; v2 ]; T_irb.cast (cs, ns) v2 ];
       ]
     in
     let disc v1 v2 =
       Formula.and_of
         [
           Formula.mk_neg (Formula.eq v2 (T_irb.cast (T_int.SInt, cs) (i 1)));
           Formula.mk_atom (T_irb.geq_of ns (aff [| c 3; c 1; c (-1); c 0 |] [ v1; v2 ]) zero);
         ]
     in
     Formula.and_of
       [
         disc b1 b2;
         Formula.and_of
           [ disc a1 a2; Formula.mk_imply (disc b1 b2) (lex ns zero (side a1 a2) (side b1 b2)) ];
       ]
   in
   let ci n = i n and cr n = T_real.mk_real (Q.of_ints n 2) in
   let sel0 = i 0 and sels = Term.mk_var (tv "sel") T_int.SInt in
   let rankings =
     [
       ("ranking over integers", T_int.SInt, ranking T_int.SInt T_int.SInt ci sel0);
       ("ranking over reals, rational coefficients, a variable selector",
         T_real.SReal, ranking T_real.SReal T_real.SReal cr sels);
       ("integer coordinates ranked over the reals",
         T_int.SInt, ranking T_int.SInt T_real.SReal cr (i 1));
       ( "union of two rankings, as a disjunctively well-founded key accumulates",
         T_int.SInt,
         Formula.or_of
           [ Formula.mk_false (); ranking T_int.SInt T_int.SInt ci sel0;
             ranking T_int.SInt T_int.SInt (fun n -> i (n + 1)) (i 1) ] );
     ]
   in
   List.iter rankings ~f:(fun (name, cs, phi) ->
       let params = List.map [ "a1"; "a2"; "b1"; "b2" ] ~f:(fun n -> (tv n, cs)) in
       let senv =
         Map.Poly.of_alist_exn
         @@ ((tv "sel", E.of_old_sort T_int.SInt) :: List.map params ~f:(fun (v, s) -> (v, E.of_old_sort s)))
       in
       (* the round trip, with the ranking's own variables in scope *)
       (let name = "formula: " ^ name in
        guard name ~input:(fun () -> show Formula.str_of phi) (fun () ->
            let n = E.of_old_formula phi in
            let phi' = E.to_old_fml exi_senv senv n in
            report name (eq_fml phi phi')
              ~input:(fun () -> show Formula.str_of phi)
              ~output:(fun () -> show Formula.str_of phi')));
       (* substituted for its key [W] on the higher-order side *)
       let name = "substituted for its key: " ^ name in
       guard name ~input:(fun () -> show Formula.str_of phi) (fun () ->
           let cvs = [ va "c1" cs; va "c2" cs ] and x1 = va "x1" cs and x2 = va "x2" cs in
           let one = T_irb.cast (T_int.SInt, cs) (i 1) in
           let args = cvs @ [ T_irb.sub_of cs x1 one; T_irb.add_of cs x2 x1 ] in
           let flag = va "flag" T_bool.SBool in
           let context w =
             Formula.or_of [ Formula.mk_neg (Formula.of_bool_term flag); w ]
           in
           let with_key =
             context
               (atomf (Atom.mk_pvar_app (Ident.Pvar "W") (List.map params ~f:snd) args))
           in
           let lam =
             E.mk_lambda
               (List.map params ~f:(fun (v, s) -> (v, E.of_old_sort s)))
               (E.of_old_formula phi)
           in
           let uni =
             Map.Poly.of_alist_exn
               [
                 (tv "c1", E.of_old_sort cs); (tv "c2", E.of_old_sort cs);
                 (tv "x1", E.of_old_sort cs); (tv "x2", E.of_old_sort cs);
                 (tv "flag", E.of_old_sort T_bool.SBool); (tv "sel", E.of_old_sort T_int.SInt);
               ]
           in
           let got =
             E.to_old_fml Map.Poly.empty uni
             @@ E.subst (Map.Poly.singleton (tv "W") lam) (E.of_old_formula with_key)
           in
           let expected =
             context
               (Formula.subst
                  (Map.Poly.of_alist_exn (List.zip_exn (List.map params ~f:fst) args))
                  phi)
           in
           (* equal structurally, or -- the conversion may reassociate a
              reduced redex -- equivalent after the simplifier resolves every
              [case], which Z3 cannot read *)
           let equivalent () =
             let pin = Formula.and_of (Formula.mk_range sels Z.zero Z.one) in
             match
               Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty
                 [ Formula.and_of
                     [ pin; Formula.mk_neg
                              (Formula.mk_iff (Evaluator.simplify expected)
                                 (Evaluator.simplify got)) ] ]
             with
             | `Unsat -> true
             | _ -> false
           in
           let identical = eq_fml expected got in
           if not identical then
             printf "      (%s: not identical, compared by equivalence)\n" name;
           report name (identical || equivalent ())
             ~input:(fun () -> show Formula.str_of expected)
             ~output:(fun () -> show Formula.str_of got))));
  printf "%d ok, %d failed, %d known failures\n" !ok !bad !known;
  if !bad > 0 then exit 1
