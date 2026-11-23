(* Does model-based projection keep its contract?

   [Mbp.<Theory>.model_based_projection ~print model x atoms] is supposed to return a set of
   atoms A' -- read as a conjunction -- such that

     (1) A' does not mention x,
     (2) the model satisfies A',
     (3) A' implies  exists x. (conjunction of the input atoms),
     (4) and, as a consequence of (2) and (3) that needs no model: if  exists x. input  is
         satisfiable then A' must be satisfiable too.

   (4) earns its place because (3) alone cannot catch a projection that returns `false`:
   `false` implies everything. And (2) cannot always be checked, because a model here is a map
   from *variables* to terms and so cannot say what a selector applied off its constructor
   denotes -- which is exactly the situation `x = tl(x)` is in.

   Nothing checked any of the three. The rules are reached only through MuCyc's proof search,
   and then only under a config whose refinement strategy selects them, so several of them have
   never run on any input the repository ships -- which is the position a wrong rule can sit in
   indefinitely. This exercises them directly and asks Z3 about (3).

   Each case also states its own precondition, that the model satisfies the input atoms; a case
   that fails there is a broken case, not a broken projection, and is reported separately.

   Build and run with
     dune build test/mbp_contract.exe && ./_build/default/test/mbp_contract.exe
   Expected output: "checked N cases: K ok, 0 violations, ..." and the same for the driver
   phase, exit status 0.  An UNDECIDED line prints the result, so that the implication Z3
   could not decide (an existential over an array or a datatype) can be checked by hand. *)
open Core
open Ast
open Ast.LogicOld

let fenv = Map.Poly.empty

(* set MBP_TRACE=1 to see what a rule does -- one of them can loop, and the trace is the
   only way to see which rewrite is not making progress *)
let tracing = Option.is_some (Sys.getenv "MBP_TRACE")

let no_print (s : string lazy_t) =
  if tracing then printf "   %s\n%!" (Lazy.force s)

(* --- a list datatype, registered globally so evaluation and Z3 conversion can see it --- *)

let lst_name = "Lst"

let lst_dt =
  let sel_hd = Datatype.mk_sel "hd" T_int.SInt in
  (* the recursive position is held by *name*, which is what keeps the value acyclic *)
  let sel_tl = Datatype.mk_insel "tl" lst_name [] in
  let conses =
    [ Datatype.mk_cons "nil"; Datatype.mk_cons "cons" ~sels:[ sel_hd; sel_tl ] ]
  in
  Datatype.make lst_name
    [ { (Datatype.mk_dt lst_name []) with conses } ]
    Datatype.FDt

let () = update_dtenv @@ DTEnv.update_dt (get_dtenv ()) lst_dt

(* a two-element enumeration: the finite-domain rule only does something interesting when the
   sort is small enough that n disequalities can exhaust it *)
let col_name = "Col"

let col_dt =
  let conses = [ Datatype.mk_cons "red"; Datatype.mk_cons "green" ] in
  Datatype.make col_name
    [ { (Datatype.mk_dt col_name []) with conses } ]
    Datatype.FDt

let () = update_dtenv @@ DTEnv.update_dt (get_dtenv ()) col_dt
let scol = T_dt.SDT col_dt
let red = T_dt.mk_cons col_dt "red" []
let green = T_dt.mk_cons col_dt "green" []
let slst = T_dt.SDT lst_dt
let nil = T_dt.mk_cons lst_dt "nil" []
let cons h t = T_dt.mk_cons lst_dt "cons" [ h; t ]
let tl t = T_dt.mk_sel lst_dt "tl" t
let hd t = T_dt.mk_sel lst_dt "hd" t

(* --- shorthands --- *)

let i n = T_int.mk_int (Z.of_int n)
let sarr = T_array.SArray (T_int.SInt, T_int.SInt)
let sel a k = T_array.mk_select T_int.SInt T_int.SInt a k
let sto a k v = T_array.mk_store T_int.SInt T_int.SInt a k v
let bv ~w n = T_bv.mk_bvnum ~size:(Some w) (Z.of_int n)
let var name sort = Term.mk_var (Ident.Tvar name) sort
let eq t1 t2 = Atom.mk_app (Predicate.Psym T_bool.Eq) [ t1; t2 ]
let neq t1 t2 = Atom.mk_app (Predicate.Psym T_bool.Neq) [ t1; t2 ]
let model = Map.Poly.of_alist_exn

type case = {
  name : string;
  sort : Sort.t;
  xname : string;
  atoms : Atom.t list;
  model : (Ident.tvar, Term.t) Map.Poly.t;
  proj :
    print:(string lazy_t -> unit) ->
    TermSubst.t ->
    Ident.tvar ->
    Atom.t Set.Poly.t ->
    Atom.t Set.Poly.t;
}

let x_of c = Ident.Tvar c.xname

let base_cases : case list =
  let x_i = var "x" T_int.SInt and y_i = var "y" T_int.SInt in
  let x_l = var "x" slst and y_l = var "y" slst in
  let x_b = var "x" (T_bv.SBV (Some 8)) and y_b = var "y" (T_bv.SBV (Some 8)) in
  let c_b = var "c" (T_bv.SBV (Some 8)) in
  let x_4 = var "x" (T_bv.SBV (Some 4)) in
  let sq_concat u =
    T_bv.mk_bvconcat ~size1:(Some 4) ~size2:(Some 4)
      (T_bv.mk_bvmul ~size:(Some 4) u u)
      u
  in
  [
    (* --- integers, as a control: these rules are exercised by real inputs --- *)
    {
      name = "lia: x = y + 1";
      sort = T_int.SInt;
      xname = "x";
      atoms = [ eq x_i (T_int.mk_add y_i (i 1)) ];
      model = model [ (Ident.Tvar "x", i 4); (Ident.Tvar "y", i 3) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      name = "lia: 0 <= x /\\ x <= y";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          Atom.mk_app (Predicate.Psym T_int.Geq) [ x_i; i 0 ];
          Atom.mk_app (Predicate.Psym T_int.Leq) [ x_i; y_i ];
        ];
      model = model [ (Ident.Tvar "x", i 2); (Ident.Tvar "y", i 5) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      (* a divisibility atom sends LIA down the branch that introduces its own fresh variable;
         the code that would record that variable's value in the model is behind `if true then
         model else ...`, so this is where that shows up if it shows up *)
      name = "lia: 2 | x /\\ 0 <= x /\\ x <= y";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          Atom.mk_app (Predicate.Psym T_int.PDiv) [ i 2; x_i ];
          Atom.mk_app (Predicate.Psym T_int.Geq) [ x_i; i 0 ];
          Atom.mk_app (Predicate.Psym T_int.Leq) [ x_i; y_i ];
        ];
      model = model [ (Ident.Tvar "x", i 4); (Ident.Tvar "y", i 9) ];
      proj = Mbp.LIA.model_based_projection;
    };
    (* --- bit-vectors: an invertible equation, and a masked one --- *)
    {
      name = "bv: x + y = 0";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms = [ eq (T_bv.mk_bvadd ~size:(Some 8) x_b y_b) (bv ~w:8 0) ];
      model =
        model [ (Ident.Tvar "x", bv ~w:8 3); (Ident.Tvar "y", bv ~w:8 253) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      name = "bv: x & 0x0f = y & 0x0f";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms =
        [
          eq
            (T_bv.mk_bvand ~size:(Some 8) x_b (bv ~w:8 15))
            (T_bv.mk_bvand ~size:(Some 8) y_b (bv ~w:8 15));
        ];
      model =
        model [ (Ident.Tvar "x", bv ~w:8 21); (Ident.Tvar "y", bv ~w:8 5) ];
      proj = Mbp.BV.model_based_projection;
    };
    (* --- datatypes: the rules that no shipped input reaches --- *)
    {
      name = "adt: x = cons(1, nil)";
      sort = slst;
      xname = "x";
      atoms = [ eq x_l (cons (i 1) nil) ];
      model = model [ (Ident.Tvar "x", cons (i 1) nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      name = "adt: x = cons(1, y) /\\ hd(x) = 1";
      sort = slst;
      xname = "x";
      atoms = [ eq x_l (cons (i 1) y_l); eq (hd x_l) (i 1) ];
      model = model [ (Ident.Tvar "x", cons (i 1) nil); (Ident.Tvar "y", nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      name = "adt: x <> nil (disequality only)";
      sort = slst;
      xname = "x";
      atoms = [ neq x_l nil ];
      model = model [ (Ident.Tvar "x", cons (i 7) nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      name = "adt: hd(x) = 1";
      sort = slst;
      xname = "x";
      atoms = [ eq (hd x_l) (i 1) ];
      model = model [ (Ident.Tvar "x", cons (i 1) nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      name = "adt: tl(x) = nil";
      sort = slst;
      xname = "x";
      atoms = [ eq (tl x_l) nil ];
      model = model [ (Ident.Tvar "x", cons (i 1) nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      (* reaches the selector expansion: x is only mentioned under selectors, so it has to be
         replaced by a constructor application over fresh variables *)
      name = "adt: hd(x) = 1 /\\ tl(x) = nil";
      sort = slst;
      xname = "x";
      atoms = [ eq (hd x_l) (i 1); eq (tl x_l) nil ];
      model = model [ (Ident.Tvar "x", cons (i 1) nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      (* two disequalities over a two-element sort: the finite-domain rule cannot answer `true`
         here, and has to record which of the partners coincide *)
      name = "adt(enum): x <> y /\\ x <> z, |Col| = 2";
      sort = scol;
      xname = "x";
      atoms =
        [ neq (var "x" scol) (var "y" scol); neq (var "x" scol) (var "z" scol) ];
      model =
        model
          [
            (Ident.Tvar "x", red);
            (Ident.Tvar "y", green);
            (Ident.Tvar "z", green);
          ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      (* an even coefficient: the equation is solvable only on the low bits, and the top ones
         are freed into a fresh variable *)
      name = "bv: x << 1 = 6";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms = [ eq (T_bv.mk_bvshl ~size:(Some 8) x_b (bv ~w:8 1)) (bv ~w:8 6) ];
      model = model [ (Ident.Tvar "x", bv ~w:8 3) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* a disequality under a mask, with a second atom on x so the rule is allowed to fire *)
      name = "bv: (x & 0xf0) <> 0 /\\ x <u 200";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms =
        [
          neq (T_bv.mk_bvand ~size:(Some 8) x_b (bv ~w:8 240)) (bv ~w:8 0);
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLt (Some 8, Some false)))
            [ x_b; bv ~w:8 200 ];
        ];
      model = model [ (Ident.Tvar "x", bv ~w:8 20) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* two slices of x and no arithmetic on it: x has to be split at the cut points *)
      name = "bv: x[3:0] = 5 /\\ x[7:4] = 2";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms =
        [
          eq (T_bv.mk_bvextract ~size:(Some 4) 3 0 x_b) (bv ~w:4 5);
          eq (T_bv.mk_bvextract ~size:(Some 4) 7 4 x_b) (bv ~w:4 2);
        ];
      model = model [ (Ident.Tvar "x", bv ~w:8 37) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* a signed comparison, which is rewritten to an unsigned one before anything else *)
      name = "bv: x <s y";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms =
        [
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLt (Some 8, Some true)))
            [ x_b; y_b ];
        ];
      model =
        model [ (Ident.Tvar "x", bv ~w:8 200); (Ident.Tvar "y", bv ~w:8 5) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* two one-sided bounds: the interval rule has to pick an endpoint *)
      name = "bv: 3 <u x /\\ x <u 10";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms =
        [
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLt (Some 8, Some false)))
            [ bv ~w:8 3; x_b ];
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLt (Some 8, Some false)))
            [ x_b; bv ~w:8 10 ];
        ];
      model = model [ (Ident.Tvar "x", bv ~w:8 7) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* both conjuncts compare a masked term against the same universal, and the two masks pull
         in opposite directions, so neither alone pins x *)
      name = "bv: (x & 0x0f) <=u c /\\ c <=u (x | 0x0f)";
      sort = T_bv.SBV (Some 8);
      xname = "x";
      atoms =
        [
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLeq (Some 8, Some false)))
            [ T_bv.mk_bvand ~size:(Some 8) x_b (bv ~w:8 15); c_b ];
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLeq (Some 8, Some false)))
            [ c_b; T_bv.mk_bvor ~size:(Some 8) x_b (bv ~w:8 15) ];
        ];
      model = model [ (Ident.Tvar "x", bv ~w:8 5); (Ident.Tvar "c", bv ~w:8 5) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* the high half of the concatenation is x*x, which is not affine in x, so the arithmetic
         folding leaves the concatenation standing and the equation is split into halves *)
      name = "bv: concat(x*x, x) = 147   [x is 4-bit]";
      sort = T_bv.SBV (Some 4);
      xname = "x";
      atoms = [ eq (sq_concat x_4) (bv ~w:8 147) ];
      model = model [ (Ident.Tvar "x", bv ~w:4 3) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* the same shape negated: the disequality is witnessed on whichever half the model
         separates *)
      name = "bv: concat(x*x, x) <> 0   [x is 4-bit]";
      sort = T_bv.SBV (Some 4);
      xname = "x";
      atoms = [ neq (sq_concat x_4) (bv ~w:8 0) ];
      model = model [ (Ident.Tvar "x", bv ~w:4 3) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* a constructor equation whose other side is a plain variable: the constructor has to be
         decomposed into an is_cons test and selector equations *)
      name = "adt: cons(1, x) = y";
      sort = slst;
      xname = "x";
      atoms = [ eq (cons (i 1) x_l) y_l ];
      model = model [ (Ident.Tvar "x", nil); (Ident.Tvar "y", cons (i 1) nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      name = "arr: x = store(a, 0, 1)";
      sort = sarr;
      xname = "x";
      atoms = [ eq (var "x" sarr) (sto (var "a" sarr) (i 0) (i 1)) ];
      model = model [ (Ident.Tvar "x", sto (var "a" sarr) (i 0) (i 1)) ];
      proj = Mbp.ARR.model_based_projection;
    };
    {
      name = "arr: select(x, 0) = 1";
      sort = sarr;
      xname = "x";
      atoms = [ eq (sel (var "x" sarr) (i 0)) (i 1) ];
      model =
        model
          [
            ( Ident.Tvar "x",
              sto
                (T_array.mk_const_array T_int.SInt T_int.SInt (i 0))
                (i 0) (i 1) );
          ];
      proj = Mbp.ARR.model_based_projection;
    };
    {
      (* x bounded on both sides and read by an array: the bound rules see the two
         comparisons, and the read is an atom they do not read that still mentions x *)
      name = "lra: 0 <= x <= 4 /\\ select(a, x) = 1  [real index]";
      sort = T_real.SReal;
      xname = "x";
      atoms =
        (let sra = T_array.SArray (T_real.SReal, T_real.SReal) in
         let x = var "x" T_real.SReal in
         [
           T_real.mk_rgeq x (T_real.mk_real Q.zero);
           T_real.mk_rleq x (T_real.mk_real (Q.of_int 4));
           eq
             (T_array.mk_select T_real.SReal T_real.SReal (var "a" sra) x)
             (T_real.mk_real Q.one);
         ]);
      model =
        model
          [
            (Ident.Tvar "x", T_real.mk_real Q.one);
            ( Ident.Tvar "a",
              T_array.mk_store T_real.SReal T_real.SReal
                (T_array.mk_const_array T_real.SReal T_real.SReal
                   (T_real.mk_real Q.zero))
                (T_real.mk_real Q.one) (T_real.mk_real Q.one) );
          ];
      proj = Mbp.LRA.model_based_projection;
    };
    {
      (* the same read beside two upper bounds: a witness taken between the bounds the
         model makes tightest is no witness where the other upper bound is tighter *)
      name = "lra: 0 <= x <= y /\\ x <= w /\\ select(a, x) = 1  [real index]";
      sort = T_real.SReal;
      xname = "x";
      atoms =
        (let sra = T_array.SArray (T_real.SReal, T_real.SReal) in
         let x = var "x" T_real.SReal in
         [
           T_real.mk_rgeq x (T_real.mk_real Q.zero);
           T_real.mk_rleq x (var "y" T_real.SReal);
           T_real.mk_rleq x (var "w" T_real.SReal);
           eq
             (T_array.mk_select T_real.SReal T_real.SReal (var "a" sra) x)
             (T_real.mk_real Q.one);
         ]);
      model =
        model
          [
            (Ident.Tvar "x", T_real.mk_real (Q.of_ints 1 2));
            (Ident.Tvar "y", T_real.mk_real Q.one);
            (Ident.Tvar "w", T_real.mk_real (Q.of_int 4));
            ( Ident.Tvar "a",
              T_array.mk_store T_real.SReal T_real.SReal
                (T_array.mk_const_array T_real.SReal T_real.SReal
                   (T_real.mk_real Q.zero))
                (T_real.mk_real (Q.of_ints 1 2))
                (T_real.mk_real Q.one) );
          ];
      proj = Mbp.LRA.model_based_projection;
    };
    {
      (* The acyclicity fold treats x = f(...x...) as false for *any* f. That is right for a
         constructor and wrong for a selector: SMT-LIB leaves a selector applied off its
         constructor unconstrained, so x = tl(x) holds at x = nil in a model reading
         tl(nil) as nil -- Z3 confirms it is satisfiable. *)
      name = "adt: x = tl(x)  [satisfiable at x = nil]";
      sort = slst;
      xname = "x";
      atoms = [ eq x_l (tl x_l) ];
      model = model [ (Ident.Tvar "x", nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
  ]

(* --- the shapes the cases above and the arithmetic fuzzer do not generate: quotients and
   remainders handed to the integer rule directly, a variable read as an array index beside
   a divisibility atom, Booleans, datatype testers, a projected array read through a store
   nested under arithmetic, and bit-vector division --- *)
(* a theory rule after [Mbp.resolve_ite_in_atom], the way a caller hands it an atom with a
   conditional in it: settled against the model, its condition kept as a literal *)
let with_ites proj ~print model x atoms =
  proj ~print model x
  @@ Set.Poly.map ~f:Normalizer.normalize_atom
  @@ Set.Poly.union_list
  @@ List.map (Set.to_list atoms) ~f:(Mbp.resolve_ite_in_atom model)

let shape_cases : case list =
  let x_i = var "x" T_int.SInt and y_i = var "y" T_int.SInt in
  let z_i = var "z" T_int.SInt in
  let x_r = var "x" T_real.SReal and y_r = var "y" T_real.SReal in
  let z_r = var "z" T_real.SReal and w_r = var "w" T_real.SReal in
  let x_l = var "x" slst and y_l = var "y" slst in
  let x_bo = var "x" T_bool.SBool and y_bo = var "y" T_bool.SBool in
  let x_b = var "x" (T_bv.SBV (Some 8)) and y_b = var "y" (T_bv.SBV (Some 8)) in
  let w8 = Some 8 in
  let r q = T_real.mk_real q in
  let geq a b = Atom.mk_app (Predicate.Psym T_int.Geq) [ a; b ] in
  let a_i = var "a" sarr in
  let zero_arr = T_array.mk_const_array T_int.SInt T_int.SInt (i 0) in
  [
    {
      name = "lia: x div_T 2 = y /\\ x rem_T 3 = 1  [truncated, x < 0]";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          eq (T_int.mk_div Value.Truncated x_i (i 2)) y_i;
          eq (T_int.mk_rem Value.Truncated x_i (i 3)) (i (-2));
        ];
      model = model [ (Ident.Tvar "x", i (-5)); (Ident.Tvar "y", i (-2)) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      name = "lia: x div_F (-3) >= y /\\ x mod_C 4 = z  [flooring, ceiling]";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          geq (T_int.mk_div Value.Flooring x_i (i (-3))) y_i;
          eq (T_int.mk_rem Value.Ceiling x_i (i 4)) z_i;
        ];
      model =
        model
          [ (Ident.Tvar "x", i 7); (Ident.Tvar "y", i (-3)); (Ident.Tvar "z", i (-1)) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      name = "lia: y div_E x = 2 /\\ 1 <= x  [non-constant divisor]";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [ eq (T_int.mk_div Value.Euclidean y_i x_i) (i 2); geq x_i (i 1) ];
      model = model [ (Ident.Tvar "x", i 3); (Ident.Tvar "y", i 7) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      name = "lia: 2x - 4y >= 1 /\\ -6x + z >= 0  [both signs, gcd 2]";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          geq (T_int.mk_sub (T_int.mk_mul (i 2) x_i) (T_int.mk_mul (i 4) y_i)) (i 1);
          geq (T_int.mk_add (T_int.mk_mul (i (-6)) x_i) z_i) (i 0);
        ];
      model =
        model [ (Ident.Tvar "x", i 3); (Ident.Tvar "y", i 1); (Ident.Tvar "z", i 20) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      (* a divisibility atom makes the rule replace x by a residue plus a multiple of a
         fresh variable, and the array read is the atom no bound rule reads, so the fresh
         variable has to be eliminated by its value -- which the model has to hold *)
      name = "lia: 2 | x /\\ 0 <= x /\\ select(a, x) = 1  [index beside a divisibility]";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          Atom.mk_app (Predicate.Psym T_int.PDiv) [ i 2; x_i ];
          geq x_i (i 0);
          eq (sel a_i x_i) (i 1);
        ];
      model =
        model [ (Ident.Tvar "x", i 4); (Ident.Tvar "a", sto zero_arr (i 4) (i 1)) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      name = "lia: x <> y /\\ 3x <> z /\\ x >= 0";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [ neq x_i y_i; neq (T_int.mk_mul (i 3) x_i) z_i; geq x_i (i 0) ];
      model =
        model [ (Ident.Tvar "x", i 2); (Ident.Tvar "y", i 5); (Ident.Tvar "z", i 7) ];
      proj = Mbp.LIA.model_based_projection;
    };
    {
      (* strict and non-strict bounds that tie in the model, on both sides *)
      name = "lra: y < x /\\ z <= x /\\ x < w /\\ x <= w  [ties y = z]";
      sort = T_real.SReal;
      xname = "x";
      atoms =
        [
          T_real.mk_rgt x_r y_r;
          T_real.mk_rgeq x_r z_r;
          T_real.mk_rlt x_r w_r;
          T_real.mk_rleq x_r w_r;
        ];
      model =
        model
          [
            (Ident.Tvar "x", r (Q.of_ints 1 2));
            (Ident.Tvar "y", r Q.zero);
            (Ident.Tvar "z", r Q.zero);
            (Ident.Tvar "w", r Q.one);
          ];
      proj = Mbp.LRA.model_based_projection;
    };
    {
      name = "lra: 2x <> y /\\ x - z > 0 /\\ x <= 3";
      sort = T_real.SReal;
      xname = "x";
      atoms =
        [
          neq (T_real.mk_rmul (r (Q.of_int 2)) x_r) y_r;
          T_real.mk_rgt (T_real.mk_rsub x_r z_r) (r Q.zero);
          T_real.mk_rleq x_r (r (Q.of_int 3));
        ];
      model =
        model
          [
            (Ident.Tvar "x", r Q.one);
            (Ident.Tvar "y", r (Q.of_int 5));
            (Ident.Tvar "z", r Q.zero);
          ];
      proj = Mbp.LRA.model_based_projection;
    };
    {
      name = "bool: x = (y /\\ z > 0) /\\ x <> w";
      sort = T_bool.SBool;
      xname = "x";
      atoms =
        [
          eq x_bo
            (T_bool.of_formula
               (Formula.mk_and (Formula.of_bool_var (Ident.Tvar "y"))
                  (Formula.mk_atom (T_int.mk_gt z_i (i 0)))));
          neq x_bo (var "w" T_bool.SBool);
        ];
      model =
        model
          [
            (Ident.Tvar "x", T_bool.mk_true ());
            (Ident.Tvar "y", T_bool.mk_true ());
            (Ident.Tvar "z", i 1);
            (Ident.Tvar "w", T_bool.mk_false ());
          ];
      proj = Mbp.Boolean.model_based_projection;
    };
    {
      name = "bool: x <> y";
      sort = T_bool.SBool;
      xname = "x";
      atoms = [ neq x_bo y_bo ];
      model =
        model
          [ (Ident.Tvar "x", T_bool.mk_false ()); (Ident.Tvar "y", T_bool.mk_true ()) ];
      proj = Mbp.Boolean.model_based_projection;
    };
    {
      name = "adt: is_cons(x) /\\ hd(x) = 2 /\\ x <> y";
      sort = slst;
      xname = "x";
      atoms =
        [ T_dt.mk_is_cons lst_dt "cons" x_l; eq (hd x_l) (i 2); neq x_l y_l ];
      model =
        model [ (Ident.Tvar "x", cons (i 2) nil); (Ident.Tvar "y", cons (i 2) (cons (i 2) nil)) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      name = "adt: not is_nil(x) /\\ tl(x) = y /\\ x <> cons(1, y)";
      sort = slst;
      xname = "x";
      atoms =
        [
          T_dt.mk_is_not_cons lst_dt "nil" x_l;
          eq (tl x_l) y_l;
          neq x_l (cons (i 1) y_l);
        ];
      model =
        model [ (Ident.Tvar "x", cons (i 3) nil); (Ident.Tvar "y", nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      name = "adt: is_nil(x) /\\ x <> y  [tester only]";
      sort = slst;
      xname = "x";
      atoms = [ T_dt.mk_is_cons lst_dt "nil" x_l; neq x_l y_l ];
      model = model [ (Ident.Tvar "x", nil); (Ident.Tvar "y", cons (i 1) nil) ];
      proj = Mbp.ADT.model_based_projection;
    };
    {
      (* the read through a store sits under an addition, not at the top of the atom *)
      name = "arr: select(store(x, 0, 1), y) + 1 = z";
      sort = sarr;
      xname = "x";
      atoms =
        [ eq (T_int.mk_add (sel (sto (var "x" sarr) (i 0) (i 1)) y_i) (i 1)) z_i ];
      model =
        model
          [
            (Ident.Tvar "x", sto zero_arr (i 3) (i 5));
            (Ident.Tvar "y", i 3);
            (Ident.Tvar "z", i 6);
          ];
      proj = Mbp.ARR.model_based_projection;
    };
    {
      name = "arr: select(x, y) = 1 /\\ select(x, z) = 2 /\\ x <> b";
      sort = sarr;
      xname = "x";
      atoms =
        [
          eq (sel (var "x" sarr) y_i) (i 1);
          eq (sel (var "x" sarr) z_i) (i 2);
          neq (var "x" sarr) (var "b" sarr);
        ];
      model =
        model
          [
            (Ident.Tvar "x", sto (sto zero_arr (i 0) (i 1)) (i 1) (i 2));
            (Ident.Tvar "y", i 0);
            (Ident.Tvar "z", i 1);
            (Ident.Tvar "b", zero_arr);
          ];
      proj = Mbp.ARR.model_based_projection;
    };
    {
      name = "bv: udiv(x, 3) = y /\\ urem(x, 4) = 1";
      sort = T_bv.SBV w8;
      xname = "x";
      atoms =
        [
          eq (T_bv.mk_bvdiv ~size:w8 ~signed:(Some false) x_b (bv ~w:8 3)) y_b;
          eq (T_bv.mk_bvrem ~size:w8 ~signed:(Some false) x_b (bv ~w:8 4)) (bv ~w:8 1);
        ];
      model = model [ (Ident.Tvar "x", bv ~w:8 13); (Ident.Tvar "y", bv ~w:8 4) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      name = "bv: sdiv(y, x) = 1 /\\ x <u 100  [non-constant divisor]";
      sort = T_bv.SBV w8;
      xname = "x";
      atoms =
        [
          eq (T_bv.mk_bvdiv ~size:w8 ~signed:(Some true) y_b x_b) (bv ~w:8 1);
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLt (w8, Some false)))
            [ x_b; bv ~w:8 100 ];
        ];
      model = model [ (Ident.Tvar "x", bv ~w:8 7); (Ident.Tvar "y", bv ~w:8 9) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      name = "bv: srem(x, 5) = y /\\ x <s 0";
      sort = T_bv.SBV w8;
      xname = "x";
      atoms =
        [
          eq (T_bv.mk_bvrem ~size:w8 ~signed:(Some true) x_b (bv ~w:8 5)) y_b;
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLt (w8, Some true)))
            [ x_b; bv ~w:8 0 ];
        ];
      (* x = -7 = 249: srem(-7, 5) = -2 = 254 *)
      model = model [ (Ident.Tvar "x", bv ~w:8 249); (Ident.Tvar "y", bv ~w:8 254) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      name = "bv: udiv(y, x) = 2 /\\ sext(x[3:0]) <s 0  [non-constant divisor, slice]";
      sort = T_bv.SBV w8;
      xname = "x";
      atoms =
        [
          eq (T_bv.mk_bvdiv ~size:w8 ~signed:(Some false) y_b x_b) (bv ~w:8 2);
          Atom.mk_app
            (Predicate.Psym (T_bv.BVLt (w8, Some true)))
            [
              T_bv.mk_bvsext ~size:(Some 4) 4
                (T_bv.mk_bvextract ~size:(Some 8) 3 0 x_b);
              bv ~w:8 0;
            ];
        ];
      model = model [ (Ident.Tvar "x", bv ~w:8 12); (Ident.Tvar "y", bv ~w:8 25) ];
      proj = Mbp.BV.model_based_projection;
    };
    {
      (* a conditional on x: the caller resolves it against the model first *)
      name = "lia+ite: ite(x > 0, x, -x) = y /\\ x <= z";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          eq
            (T_bool.mk_if_then_else
               (T_bool.of_atom (T_int.mk_gt x_i (i 0)))
               x_i (T_int.mk_neg x_i))
            y_i;
          Atom.mk_app (Predicate.Psym T_int.Leq) [ x_i; z_i ];
        ];
      model =
        model [ (Ident.Tvar "x", i (-3)); (Ident.Tvar "y", i 3); (Ident.Tvar "z", i 0) ];
      proj = with_ites Mbp.LIA.model_based_projection;
    };
    {
      name = "lia+ite: ite(b, x, 2x) >= y /\\ x <= 3  [Boolean condition]";
      sort = T_int.SInt;
      xname = "x";
      atoms =
        [
          geq
            (T_bool.mk_if_then_else (var "b" T_bool.SBool) x_i
               (T_int.mk_mul (i 2) x_i))
            y_i;
          Atom.mk_app (Predicate.Psym T_int.Leq) [ x_i; i 3 ];
        ];
      model =
        model
          [
            (Ident.Tvar "x", i 2);
            (Ident.Tvar "y", i 3);
            (Ident.Tvar "b", T_bool.mk_false ());
          ];
      proj = with_ites Mbp.LIA.model_based_projection;
    };
  ]

let cases = base_cases @ shape_cases

(* --- the three checks --- *)

(* Z3 needs a deadline here: it does not terminate on `not (exists x. nil = tl x)`, which
   is the shape check (3) builds for a datatype case whose projection is `true`.  An
   undecided query is reported as undecided, never as a violation. *)
let sat_of_z3 phi =
  Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv [ phi ]

let () =
  let checked = ref 0 and ok = ref 0 and skipped2 = ref 0 and viol = ref 0 in
  let undecided = ref 0 in
  List.iter cases ~f:(fun c ->
      incr checked;
      (* named before it runs: a projection rule can loop, and then the last
         line printed is the case to look at *)
      printf "-- %s\n%!" c.name;
      let x = x_of c in
      (* the real callers hand the projection normalized atoms (FrameSearch's [preprocess]
         maps [Normalizer.normalize_atom] over them), and the integer rules assume it *)
      let c =
        { c with atoms = List.map c.atoms ~f:Normalizer.normalize_atom }
      in
      let atoms = Set.Poly.of_list c.atoms in
      let conj = Formula.and_of @@ List.map c.atoms ~f:Formula.mk_atom in
      let report what detail =
        incr viol;
        printf "VIOLATION [%s] %s\n    input: %s\n    %s\n" c.name what
          (Formula.str_of conj) detail
      in
      (* (2) is only checkable when the evaluator can decide the input under this model; a
         selector applied off its constructor has no value a variable map can supply *)
      let pre =
        try Evaluator.eval @@ Evaluator.simplify @@ Formula.subst c.model conj
        with _ -> false
      in
      if not pre then (
        incr skipped2;
        printf
          "NOTE [%s]: check (2) skipped -- the model cannot decide the input \
           (a variable map cannot interpret a selector off its constructor)\n"
          c.name);
      match c.proj ~print:no_print c.model x atoms with
      | exception e -> report "the projection raised" (Exn.to_string e)
      | res -> (
          let res_conj =
            Formula.and_of @@ List.map (Set.to_list res) ~f:Formula.mk_atom
          in
          let detail = "result: " ^ Formula.str_of res_conj in
          let mentions_x =
            Set.exists res ~f:(fun a -> Set.mem (Atom.fvs_of a) x)
          in
          let model_ok =
            (not pre)
            ||
              try
                Evaluator.eval @@ Evaluator.simplify
                @@ Formula.subst c.model res_conj
              with _ -> false
          in
          let ex = Formula.mk_exists [ (x, c.sort) ] conj in
          (* (3) result => exists x. input, i.e. result /\ not (exists x. input) is unsat *)
          let implies_exists =
            sat_of_z3 (Formula.mk_and res_conj (Formula.mk_neg ex))
          in
          (* (4) exists x. input satisfiable => result satisfiable *)
          let keeps_sat =
            match sat_of_z3 ex with
            | `Sat _ -> (
                match sat_of_z3 res_conj with
                | `Sat _ -> `Ok
                | `Unsat -> `Lost
                | _ -> `Undecided)
            | _ -> `Ok
          in
          if mentions_x then
            report "(1) the result still mentions the eliminated variable"
              detail
          else if not model_ok then
            report "(2) the model does not satisfy the result" detail
          else
            match (implies_exists, keeps_sat) with
            | `Unsat, `Ok -> incr ok
            | `Sat _, _ ->
                report "(3) the result does not imply the existential" detail
            | _, `Lost ->
                report
                  "(4) the input has a witness but the result is unsatisfiable"
                  detail
            | _ ->
                incr undecided;
                printf
                  "UNDECIDED [%s] Z3 could not decide the contract query\n\
                  \    input: %s\n\
                  \    %s\n"
                  c.name (Formula.str_of conj) detail));
  printf
    "checked %d cases: %d ok, %d violations, %d undecided, %d with check (2) \
     skipped\n"
    !checked !ok !viol !undecided !skipped2;
  (* The same shapes through the projection driver the proof search calls, which routes
     each variable to its theory rule and falls back on the model's value when a rule
     raises -- so a rule that raises is not a violation here, while a result that still
     mentions x, or one the model falsifies, is one that reaches a solver. *)
  let dchecked = ref 0 and dok = ref 0 and dviol = ref 0 and dundec = ref 0 in
  List.iter shape_cases ~f:(fun c ->
      incr dchecked;
      printf "-- driver: %s\n%!" c.name;
      let x = x_of c in
      let conj =
        Formula.and_of
        @@ List.map c.atoms ~f:(fun a -> Formula.mk_atom (Normalizer.normalize_atom a))
      in
      let report what detail =
        incr dviol;
        printf "VIOLATION (driver) [%s] %s\n    input: %s\n    %s\n" c.name what
          (Formula.str_of conj) detail
      in
      match
        Interpolation.MbpProject.get_mbp_with
          ~conditionals:Interpolation.MbpProject.All_paths ~check_validity:false
          ~print:no_print c.model
          (Set.Poly.singleton (x, c.sort))
          conj
      with
      | exception e -> report "the driver raised" (Exn.to_string e)
      | res -> (
          let detail = "result: " ^ Formula.str_of res in
          let model_ok =
            try Evaluator.eval @@ Evaluator.simplify @@ Formula.subst c.model res
            with _ -> false
          in
          if Set.mem (Formula.fvs_of res) x then
            report "(1) the result still mentions the eliminated variable" detail
          else if not model_ok then
            report "(2) the model does not satisfy the result" detail
          else
            match
              sat_of_z3
                (Formula.mk_and res
                   (Formula.mk_neg (Formula.mk_exists [ (x, c.sort) ] conj)))
            with
            | `Unsat -> incr dok
            | `Sat _ -> report "(3) the result does not imply the existential" detail
            | _ ->
                incr dundec;
                printf "UNDECIDED (driver) [%s]\n    %s\n" c.name detail));
  printf "driver: checked %d cases: %d ok, %d violations, %d undecided\n"
    !dchecked !dok !dviol !dundec;
  viol := !viol + !dviol;
  (* The contract checks above cannot pin a fold that is *supposed* to produce `false`: an
     unsatisfiable input has no model, so it cannot be a contract case at all, and "the result
     implies the existential" is vacuous. These pin the sound half directly, so that narrowing
     a fold to fix an unsound case cannot silently switch off the case it was right about. *)
  let musts =
    [
      ( "adt: x = cons(1, x) must fold to false (acyclicity, constructor path)",
        slst,
        "x",
        [ eq (var "x" slst) (cons (i 1) (var "x" slst)) ],
        Mbp.ADT.model_based_projection );
      ( "adt: x = cons(1, cons(2, x)) must fold to false (nested constructors)",
        slst,
        "x",
        [ eq (var "x" slst) (cons (i 1) (cons (i 2) (var "x" slst))) ],
        Mbp.ADT.model_based_projection );
    ]
  in
  let mok = ref 0 and mbad = ref 0 in
  List.iter musts ~f:(fun (name, _sort, xname, atoms, proj) ->
      let res =
        try
          proj ~print:no_print Map.Poly.empty (Ident.Tvar xname)
            (Set.Poly.of_list (List.map atoms ~f:Normalizer.normalize_atom))
        with _ -> Set.Poly.empty
      in
      let is_false =
        Set.exists res ~f:(function Atom.False _ -> true | _ -> false)
      in
      if is_false then incr mok
      else (
        incr mbad;
        printf "REGRESSION [%s]: expected false, got {%s}\n" name
          (String.concat ~sep:"; " (List.map (Set.to_list res) ~f:Atom.str_of))));
  printf "folds that must still fire: %d of %d\n" !mok (List.length musts);
  (* [Mbp.elim_ite_with_model] under a binder whose variable shares a name with one of
     the model's.  Its contract, for a formula the model satisfies: the model satisfies
     the result and the result implies the input.  Raising [IteModelUndetermined] in the
     strict mode is allowed (the caller falls back on the exhaustive rewriting). *)
  let bviol = ref 0 and bok = ref 0 in
  let valid phi = match sat_of_z3 (Formula.mk_neg phi) with `Unsat -> true | _ -> false in
  let binder_cases =
    let z = var "z" T_int.SInt and k = var "k" T_int.SInt in
    let y = var "y" T_int.SInt and a = var "a" sarr in
    [
      (* true for every z; the model's z = -1 is not the bound one *)
      ( "forall z. ite(z >= 0, z + 1, 1 - z) >= 1, model z = -1",
        model [ (Ident.Tvar "z", i (-1)); (Ident.Tvar "y", i 0) ],
        Formula.mk_and
          (Formula.mk_atom (eq y (i 0)))
          (Formula.mk_forall
             [ (Ident.Tvar "z", T_int.SInt) ]
             (Formula.mk_atom
                (T_int.mk_geq
                   (T_bool.mk_if_then_else
                      (T_bool.of_atom (T_int.mk_geq z (i 0)))
                      (T_int.mk_add z (i 1))
                      (T_int.mk_sub (i 1) z))
                   (i 1)))) );
      (* the lambda's k is not the model's k = 5 *)
      ( "a = lambda k. ite(k >= 0, 1, 0), model k = 5",
        model [ (Ident.Tvar "k", i 5) ],
        Formula.mk_atom
          (eq a
             (T_array.mk_lambda
                (Ident.Tvar "k", T_int.SInt)
                T_int.SInt
                (T_bool.mk_if_then_else
                   (T_bool.of_atom (T_int.mk_geq k (i 0)))
                   (i 1) (i 0)))) );
      (* an existential whose bound value in the model is a witness keeps the model path *)
      ( "exists z. z = 3 /\\ ite(z >= 0, 1, 0) = 1, model z = 3",
        model [ (Ident.Tvar "z", i 3) ],
        Formula.mk_exists
          [ (Ident.Tvar "z", T_int.SInt) ]
          (Formula.mk_and
             (Formula.mk_atom (eq z (i 3)))
             (Formula.mk_atom
                (eq
                   (T_bool.mk_if_then_else
                      (T_bool.of_atom (T_int.mk_geq z (i 0)))
                      (i 1) (i 0))
                   (i 1)))) );
    ]
  in
  List.iter binder_cases ~f:(fun (name, m, phi) ->
      List.iter [ true; false ] ~f:(fun lenient ->
          let name = sprintf "%s (%s)" name (if lenient then "lenient" else "strict") in
          printf "-- binder: %s\n%!" name;
          match Mbp.elim_ite_with_model ~lenient m phi with
          | exception Mbp.IteModelUndetermined when not lenient -> incr bok
          | exception e ->
              incr bviol;
              printf "VIOLATION (binder) [%s] raised %s\n" name (Exn.to_string e)
          | res ->
              let detail = "result: " ^ Formula.str_of res in
              (* (2) as "some value of the variables the model leaves free completes it":
                 the lambda case's array is not in the model *)
              let model_ok =
                match sat_of_z3 (Formula.subst m res) with `Sat _ -> true | _ -> false
              in
              if not model_ok then (
                incr bviol;
                printf "VIOLATION (binder) [%s] (2) the model does not satisfy the result\n    %s\n"
                  name detail)
              else if not (valid (Formula.mk_imply res phi)) then (
                incr bviol;
                printf "VIOLATION (binder) [%s] (3) the result does not imply the input\n    %s\n"
                  name detail)
              else incr bok));
  printf "binder: %d ok, %d violations\n" !bok !bviol;
  viol := !viol + !bviol;
  (* Connect the counters to the exit status, so that a script running this sees
     a failure when there is one.  A violation and a fold that stopped firing are
     failures; an UNDECIDED query is not -- Z3 declining to decide the contract
     query says nothing about the projection, and counting it would make the
     check fail for a reason outside the code under test. *)
  if !viol > 0 || !mbad > 0 then exit 1
