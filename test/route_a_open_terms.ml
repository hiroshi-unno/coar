(* A ground term the theory leaves open, in a synthesis constraint built by
   route (a) -- a qualifier kept symbolic over an example atom's arguments.

   Route (a) keeps each hole of a template the formula
   [(k > 0 => q) /\ (k < 0 => not q)] over the hole's parameters, and the hole is
   applied to the atom's arguments.  Four switches send atoms there: a
   parametric atom with a sort-variable parameter, the exact celled head (a
   parametric head with an array parameter), an atom of an exact step expansion
   (holding a universal cell index), and an atom sharing a parameter with
   another atom of its clause.  Under the default strategy the example's other
   parameters are grounded at default points -- an integer at [0], a sequence at
   the empty sequence, a datatype at its base constructor, an array at a
   constant array -- and the clause constraint is converted and simplified.  A
   qualifier [nth x 0 = 7] at the empty sequence, [(select a 0) div n = 1] at
   [n = 0] or a selector of the other constructor at the base constructor then
   becomes a ground term whose value the theory does not fix.  Left in the
   query it is the solver's choice, and a candidate that fails the example in
   some model is accepted.

   Built here the way constraint generation builds it, one clause per path: the
   template [P := \x. \/_d /\_q hole_dq(x)], the route-(a) hole bodies from
   [SharedParams.route_a_hole] (the function constraint generation calls), the
   default strategy's grounding with [Logic.ExtTerm.mk_dummy], the universal
   over the parameters it keeps, and the conversion and simplification the
   caller applies.  Candidates fix the selectors.  For each path:
   - the simplified constraint holds a ground open term;
   - a candidate that fails the example in some model (its literal is not
     valid) is accepted by the constraint as it was, and rejected once
     [SharedParams.close_open_terms] has bound the open term;
   - a candidate that holds in every model is accepted by both.
   Then [bind_open_terms] and [close_open_terms] directly: the identity on a
   formula without an open term (physically, and no variable drawn), one
   variable for two spellings of one read and two for two reads, nested open
   terms, the terms that are not open (in range, the right constructor, a
   nonzero or symbolic divisor), a decline where the term mentions a bound
   variable or reads a literal at a non-literal index, and a decline where the
   fresh variable would be a sequence.
     dune build test/route_a_open_terms.exe && ./_build/default/test/route_a_open_terms.exe *)
open Core
open Ast
open Ast.LogicOld
module SP = PCSatCommon.SharedParams

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int n = T_int.mk_int (Z.of_int n)
let si = T_seq.SSeq T_int.SInt

let sat phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty
      [ phi ]
  with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | _ -> None

let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi

(* a two-constructor datatype, each constructor with one integer field *)
let two_dt =
  let dt = Datatype.make "Two" [ Datatype.mk_dt "Two" [] ] Datatype.FDt in
  let a = Datatype.mk_cons "ca" ~sels:[ Datatype.mk_sel "fa" T_int.SInt ] in
  let b = Datatype.mk_cons "cb" ~sels:[ Datatype.mk_sel "fb" T_int.SInt ] in
  Datatype.add_cons (Datatype.add_cons dt a) b

let two_sort = T_dt.SDT two_dt

(* one path's clause: the predicate's formal parameters, the qualifiers over
   them, the atoms (polarity, arguments), the clause's parameters with which
   of them the default strategy grounds *)
type path = {
  name : string;
  formals : (Ident.tvar * Sort.t) list;
  quals : (Term.t list -> Formula.t) list;
  atoms : (bool * Term.t list) list;
  params : (Ident.tvar * Sort.t * bool) list;  (** [true]: grounded *)
}

let ndisj = 1
let key d q = Ident.Tvar (sprintf "#k_%d_%d" d q)

let temp_param_senv nq =
  Map.Poly.of_alist_exn
  @@ List.concat_map (List.init ndisj ~f:Fn.id) ~f:(fun d ->
      List.init nq ~f:(fun q -> (key d q, Logic.IntTerm.SInt)))

let hole d q = Ident.Tvar (sprintf "#hole_%d_%d" d q)
let pvar = Ident.Tvar "P"

(* the clause constraint as [cgen_from_pex] with the default strategy and the
   caller build it, before the open-term binding *)
let constraint_of p =
  let nq = List.length p.quals in
  let lformals =
    List.map p.formals ~f:(fun (x, s) -> (x, Logic.ExtTerm.of_old_sort s))
  in
  let fvars = List.map p.formals ~f:(fun (x, s) -> Term.mk_var x s) in
  let template =
    Logic.Term.mk_lambda lformals
    @@ Logic.BoolTerm.or_of
    @@ List.init ndisj ~f:(fun d ->
        Logic.BoolTerm.and_of
        @@ List.init nq ~f:(fun q ->
            Logic.Term.mk_var_app (hole d q)
              (List.map lformals ~f:(fun (x, _) -> Logic.Term.mk_var x))))
  in
  let hole_map =
    Map.Poly.of_alist_exn
    @@ List.concat_map (List.init ndisj ~f:Fn.id) ~f:(fun d ->
        List.mapi p.quals ~f:(fun q f ->
            ( hole d q,
              Logic.Term.mk_lambda lformals
                (SP.route_a_hole (key d q) (f fvars)) )))
  in
  let lit (polarity, args) =
    let app =
      Logic.Term.mk_var_app pvar (List.map args ~f:Logic.ExtTerm.of_old_term)
    in
    let t =
      Logic.Term.subst hole_map
      @@ Logic.Term.subst (Map.Poly.singleton pvar template) app
    in
    if polarity then t else Logic.BoolTerm.neg_of t
  in
  let phi = Logic.BoolTerm.or_of (List.map p.atoms ~f:lit) in
  let sub =
    Map.Poly.of_alist_exn
    @@ List.filter_map p.params ~f:(fun (x, s, grounded) ->
        if grounded then
          Some (x, Logic.ExtTerm.mk_dummy (Logic.ExtTerm.of_old_sort s))
        else None)
  in
  let kept =
    List.filter_map p.params ~f:(fun (x, s, grounded) ->
        if grounded then None else Some (x, Logic.ExtTerm.of_old_sort s))
  in
  let tps = temp_param_senv nq in
  let term = Logic.BoolTerm.forall kept (Logic.Term.subst sub phi) in
  (tps, Evaluator.simplify @@ Logic.ExtTerm.to_old_fml Map.Poly.empty tps term)

let fix nq cand phi =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.concat_map (List.init ndisj ~f:Fn.id) ~f:(fun d ->
        List.init nq ~f:(fun q ->
            (key d q, int (List.nth_exn (List.nth_exn cand d) q))))
  in
  Formula.subst sub phi

(* [bad_cands] fail the example in some model; [good_cands] hold in every
   model *)
let run_path p ~bad_cands ~good_cands =
  let nq = List.length p.quals in
  let tps, phi = constraint_of p in
  (match SP.bind_open_terms ~prefix:"#t_" ~temp_param_senv:tps phi with
  | SP.Bound (_, vs) ->
      check (p.name ^ ": the simplified constraint holds a ground open term")
        (not (List.is_empty vs))
  | _ ->
      check
        (p.name ^ ": the simplified constraint holds a ground open term ("
       ^ Formula.str_of phi ^ ")")
        false);
  let closed = SP.close_open_terms ~temp_param_senv:tps phi in
  List.iteri bad_cands ~f:(fun i cand ->
      let tag = sprintf "%s: violating candidate %d" p.name i in
      check (tag ^ " fails the example in some model")
        (not (valid (fix nq cand phi)));
      check
        (tag ^ " is accepted by the constraint with the open term free")
        (Stdlib.( = ) (sat (fix nq cand phi)) (Some true));
      check (tag ^ " is rejected once the open term is bound")
        (Stdlib.( = ) (sat (fix nq cand closed)) (Some false)));
  List.iteri good_cands ~f:(fun i cand ->
      let tag = sprintf "%s: sound candidate %d" p.name i in
      check (tag ^ " holds in every model") (valid (fix nq cand phi));
      check (tag ^ " is accepted with the open term free")
        (Stdlib.( = ) (sat (fix nq cand phi)) (Some true));
      check (tag ^ " is accepted once the open term is bound")
        (Stdlib.( = ) (sat (fix nq cand closed)) (Some true)))

let v x s = Term.mk_var (Ident.Tvar x) s
let x1 = Ident.Tvar "x1"
let x2 = Ident.Tvar "x2"
let p1 = Ident.Tvar "$1"
let p2 = Ident.Tvar "$2"
let arg = List.nth_exn

(* 1. [parametric.symbolic_holes]: a head with a sort-variable parameter
   (kept a variable) and a sequence parameter (grounded at the empty
   sequence) *)
let path_svar =
  let sa = Sort.SVar (Ident.Svar "a") in
  {
    name = "sort variable";
    formals = [ (x1, sa); (x2, si) ];
    quals =
      [
        (fun xs -> Formula.eq (T_seq.mk_nth T_int.SInt (arg xs 1) (int 0)) (int 7));
        (fun xs -> Formula.geq (T_seq.mk_len T_int.SInt (arg xs 1)) (int 0));
      ];
    atoms = [ (true, [ Term.mk_var p1 sa; Term.mk_var p2 si ]) ];
    params = [ (p1, sa, false); (p2, si, true) ];
  }

(* 2. [cells.head_exact]: a head with an array parameter (grounded at a
   constant array) and an integer one (grounded at 0) *)
let path_head =
  let sa = T_array.SArray (T_int.SInt, T_int.SInt) in
  {
    name = "exact celled head";
    formals = [ (x1, sa); (x2, T_int.SInt) ];
    quals =
      [
        (fun xs ->
          Formula.eq
            (T_int.mk_div Value.Euclidean
               (T_array.mk_select T_int.SInt T_int.SInt (arg xs 0) (int 0))
               (arg xs 1))
            (int 1));
        (fun xs -> Formula.geq (arg xs 1) (int 0));
      ];
    atoms = [ (true, [ Term.mk_var p1 sa; Term.mk_var p2 T_int.SInt ]) ];
    params = [ (p1, sa, true); (p2, T_int.SInt, true) ];
  }

(* 3. [cells.step_exact]: a universal cell index (kept a variable) and a
   datatype parameter (grounded at the base constructor), the qualifier
   reading the selector of the OTHER constructor *)
let other_sel =
  let d = Logic.ExtTerm.mk_dummy (Logic.ExtTerm.of_old_sort two_sort) in
  let old = Logic.ExtTerm.to_old_trm Map.Poly.empty Map.Poly.empty d in
  match old with
  | Term.FunApp (T_dt.DTCons ("ca", _, _), _, _) -> "fb"
  | _ -> "fa"

let path_step =
  {
    name = "exact step";
    formals = [ (x1, T_int.SInt); (x2, two_sort) ];
    quals =
      [
        (fun xs ->
          Formula.geq (T_dt.mk_sel two_dt other_sel (arg xs 1)) (int 0));
        (fun xs -> Formula.geq (T_int.mk_mul (arg xs 0) (arg xs 0)) (int 0));
      ];
    atoms = [ (true, [ Term.mk_var p1 T_int.SInt; Term.mk_var p2 two_sort ]) ];
    params = [ (p1, T_int.SInt, false); (p2, two_sort, true) ];
  }

let () =
  run_path path_svar ~bad_cands:[ [ [ 1; 0 ] ]; [ [ -1; 0 ] ] ]
    ~good_cands:[ [ [ 0; 1 ] ] ];
  run_path path_head ~bad_cands:[ [ [ 1; 0 ] ]; [ [ -1; 0 ] ] ]
    ~good_cands:[ [ [ 0; 1 ] ] ];
  run_path path_step ~bad_cands:[ [ [ 1; 0 ] ] ] ~good_cands:[ [ [ 0; 1 ] ] ]

(* 4. the path-3 clause with a read of a literal sequence at the universal
   index: the term depends on the bound index, so the binding declines and the
   constraint is kept as it was *)
let () =
  let p =
    {
      path_step with
      name = "exact step, read at the index";
      quals =
        [
          (fun xs ->
            Formula.eq
              (T_seq.mk_nth T_int.SInt (T_seq.mk_unit T_int.SInt (int 5)) (arg xs 0))
              (int 0));
        ];
    }
  in
  let tps, phi = constraint_of p in
  check "a read at a bound index declines"
    (match SP.bind_open_terms ~prefix:"#t_" ~temp_param_senv:tps phi with
    | SP.Declined -> true
    | _ -> false);
  let before = SP.(Atomic.get open_terms_declined) in
  check "a declined constraint is kept physically"
    (phys_equal (SP.close_open_terms ~temp_param_senv:tps phi) phi);
  check "the decline is counted"
    (SP.(Atomic.get open_terms_declined) = before + 1)

(* 5. [bind_open_terms] and [close_open_terms] on hand-made formulas *)
let tps = Map.Poly.of_alist_exn [ (Ident.Tvar "c", Logic.IntTerm.SInt) ]
let c = v "c" T_int.SInt
let y = v "y" T_int.SInt
let nth s i = T_seq.mk_nth T_int.SInt s (int i)
let unit n = T_seq.mk_unit T_int.SInt (int n)
let empty = T_seq.mk_empty T_int.SInt
let div a b = T_int.mk_div Value.Euclidean a b
let bind phi = SP.bind_open_terms ~prefix:"#t_" ~temp_param_senv:tps phi

let nvars phi =
  match bind phi with SP.Bound (_, vs) -> Some (List.length vs) | _ -> None

let () =
  let plain = Formula.geq (div c (int 2)) (T_int.mk_add c y) in
  check "no open term: No_open_term"
    (match bind plain with SP.No_open_term -> true | _ -> false);
  let b0 = SP.(Atomic.get open_terms_bound) in
  let d0 = SP.(Atomic.get open_terms_declined) in
  check "no open term: close_open_terms returns its input physically"
    (phys_equal (SP.close_open_terms ~temp_param_senv:tps plain) plain);
  check "no open term: nothing counted"
    (SP.(Atomic.get open_terms_bound) = b0
    && SP.(Atomic.get open_terms_declined) = d0);
  check "two spellings of one read share a variable"
    (Stdlib.( = )
       (nvars
          (Formula.eq (nth (unit 5) 1)
             (nth (T_seq.mk_concat T_int.SInt (unit 5) empty) 1)))
       (Some 1));
  (* the empty sequence read out of range at two element sorts: no element
     carries the sort, so the key must, or both reads share one variable of
     the first sort and the formula equates values of two different sorts *)
  (let sa = Sort.SVar (Ident.Svar "a") and sb = Sort.SVar (Ident.Svar "b") in
   let read s = T_seq.mk_nth s (T_seq.mk_empty s) (int 0) in
   let phi =
     Formula.and_of
       [
         Formula.eq (read sa) (v "xa" sa);
         Formula.eq (read sb) (v "xb" sb);
       ]
   in
   match bind phi with
   | SP.Bound (phi', vs) ->
       check "empty reads at two element sorts get two variables"
         (List.length vs = 2);
       check "each variable has the sort of the read it replaces"
         (List.for_all vs ~f:(fun (_, s) ->
              Stdlib.( = ) s sa || Stdlib.( = ) s sb)
         && List.exists vs ~f:(fun (_, s) -> Stdlib.( = ) s sa)
         && List.exists vs ~f:(fun (_, s) -> Stdlib.( = ) s sb));
       check "the bound formula is accepted by the solver (well sorted)"
         (try Option.is_some (sat phi') with Z3.Error _ -> false)
   | _ -> check "empty reads at two element sorts are bound" false);
  check "two reads get two variables"
    (Stdlib.( = )
       (nvars (Formula.eq (nth (unit 5) 1) (nth (unit 5) 2)))
       (Some 2));
  check "a division by zero and a read are two variables"
    (Stdlib.( = )
       (nvars (Formula.eq (div (int 3) (int 0)) (nth (unit 5) 1)))
       (Some 2));
  check "a nested open term: both bound"
    (Stdlib.( = ) (nvars (Formula.eq (div (nth (unit 5) 1) (int 0)) (int 3))) (Some 2));
  check "a division by zero over a template parameter is bound"
    (Stdlib.( = ) (nvars (Formula.eq (div c (int 0)) (int 3))) (Some 1));
  check "a remainder by zero is bound"
    (Stdlib.( = )
       (nvars (Formula.eq (T_int.mk_rem Value.Euclidean c (int 0)) (int 3)))
       (Some 1));
  check "a real division by zero is bound"
    (Stdlib.( = )
       (nvars
          (Formula.eq
             (T_real.mk_rdiv (T_real.mk_real Q.one) (T_real.mk_real Q.zero))
             (T_real.mk_real Q.one)))
       (Some 1));
  check "a division by zero over a bound variable declines"
    (match bind (Formula.eq (div y (int 0)) (int 3)) with
    | SP.Declined -> true
    | _ -> false);
  check "an in-range read is not open"
    (match bind (Formula.eq (nth (unit 5) 0) (int 3)) with
    | SP.No_open_term -> true
    | _ -> false);
  check "a nonzero or symbolic divisor is not open"
    (match bind (Formula.eq (T_int.mk_add (div c (int 2)) (div c y)) (int 3)) with
    | SP.No_open_term -> true
    | _ -> false);
  let cons_a = T_dt.mk_cons two_dt "ca" [ int 1 ] in
  check "the right constructor's selector is not open"
    (match bind (Formula.eq (T_dt.mk_sel two_dt "fa" cons_a) (int 1)) with
    | SP.No_open_term -> true
    | _ -> false);
  check "the other constructor's selector is bound"
    (Stdlib.( = ) (nvars (Formula.eq (T_dt.mk_sel two_dt "fb" cons_a) (int 1))) (Some 1));
  check "a read of a literal at a template-parameter index declines"
    (match bind (Formula.eq (T_seq.mk_nth T_int.SInt (unit 5) c) (int 1)) with
    | SP.Declined -> true
    | _ -> false);
  (* a read out of range of a literal sequence of sequences: the fresh
     variable would be a sequence, which the solver is not asked to bind *)
  let ssi = T_seq.SSeq si in
  let seqread =
    Formula.eq
      (T_seq.mk_nth si (T_seq.mk_unit si (unit 1)) (int 1))
      (unit 2)
  in
  ignore ssi;
  check "a sequence-valued open term is found"
    (Stdlib.( = ) (nvars seqread) (Some 1));
  check "and close_open_terms keeps the formula rather than bind a sequence"
    (phys_equal (SP.close_open_terms ~temp_param_senv:tps seqread) seqread);
  printf "route_a_open_terms: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
