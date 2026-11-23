(* Is the disjunctive DWF template a union of independent well-founded
   template instances, and does it express what one instance cannot?

   The template for a disjunctively well-founded unknown can be the union of
   k instances of the well-founded ranking template (the synthesizer's
   [dwf_predicate_template = Union_of_wf k]).  Its soundness rests on every
   instance being a union of well-founded relations whatever the solver puts
   in its parameters; its use rests on the union reaching relations no one
   instance contains.  Stated on the generated templates directly, with Z3
   deciding questions in which the template parameters are left free:
     (a) structure: one certificate per member, k times the parameters of
         one member, the qualifier holes pairwise distinct;
     (b) no self-loop at any parameter values, for k = 1, 2, 3: a union of
         well-founded relations is irreflexive, so a self-loop would be a
         member that is not well-founded;
     (c) the two-cycle (0,1), (1,0): impossible for k = 1 (one well-founded
         relation), possible for k = 2 within the template's initial bounds
         (the rankings x and -x), which is the relation the union exists for;
     (d) a mutant -- one member's body disjoined with itself, parameters
         shared -- holds no two-cycle, so (c) is the members' independence
         and not the encoding alone.
   No benchmark can state this, since an input records a problem and not the
   template a run builds for it.
     dune build test/dwf_union_template.exe && ./_build/default/test/dwf_union_template.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

(* the well-founded template's defaults: one piece, one component, no
   discriminator conjunct, coefficient bound 1, constant bound 0 *)
let config =
  match
    Template.WFPredicate.Config.of_yojson @@ Yojson.Safe.from_string "{}"
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let params = [ (Ident.Tvar "x", int); (Ident.Tvar "y", int) ]

let hspace : HypSpace.hspace =
  {
    depth = 0;
    params;
    consts = Set.Poly.empty;
    terms = Set.Poly.empty;
    quals = Set.Poly.empty;
    qdeps = Map.Poly.empty;
  }

let template k =
  let module FT =
    Template.DWFPredicate.Make
      (struct
        let config = config
      end)
      (struct
        let number = k
      end)
      (struct
        let name = Ident.Tvar "W"
        let sorts = List.map ~f:snd params
        let fenv = FunEnv.mk_empty ()
        let sol_space = Map.Poly.empty
        let id = None
      end)
  in
  let gen = FT.gen_template ~ucore:None hspace in
  (gen, FT.kind_cert_template ())

(* the template's relation as a formula over its two binders and its
   parameters, each qualifier hole read as its (empty, so true) qualifier
   conjunction; and the conjunction of its bound constraints, the hard ones
   always and the soft ones when [soft] *)
let relation_and_bounds ~soft ((_, pred), constrs, senv, holes) =
  let hole_map =
    Map.Poly.of_alist_exn
    @@ List.map holes ~f:(fun (hole, quals) ->
        assert (List.is_empty quals);
        ( hole,
          Logic.Term.mk_lambda
            (Logic.of_old_sort_env_list params)
            (Logic.BoolTerm.mk_bool true) ))
  in
  let xs, body = Logic.Term.let_lam pred in
  let env = Map.Poly.of_alist_exn (Map.Poly.to_alist senv @ xs) in
  let to_old t =
    Logic.ExtTerm.to_old_fml Map.Poly.empty env
      (Logic.ExtTerm.subst hole_map t)
  in
  let bounds =
    Formula.and_of
    @@ List.filter_map constrs ~f:(fun (hard, _, c) ->
        if hard || soft then Some (to_old c) else None)
  in
  (List.map xs ~f:fst, to_old body, bounds)

let at (xs, rel, _) a b =
  match xs with
  | [ vx; vy ] -> Formula.subst (Map.Poly.of_alist_exn [ (vx, a); (vy, b) ]) rel
  | _ -> failwith "arity"

(* the ranking term picks among the selectable terms by a [case] on a
   selector parameter, which the simplifier expands into a disjunction over
   the selector's values before Z3 is asked, as the synthesizer's constraint
   generation does *)
let ask phis =
  match
    Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty
      (List.map phis ~f:Evaluator.simplify)
  with
  | `Sat _ -> `Sat
  | `Unsat -> `Unsat
  | _ -> `Undecided

let num n = T_int.mk_int (Z.of_int n)

let () =
  let one_senv = ref 0 in
  List.iter [ 1; 2; 3 ] ~f:(fun k ->
      let ((_, _, senv, holes) as gen), certs = template k in
      (* (a) *)
      check
        (sprintf "k=%d: one certificate per member" k)
        (match certs with Some l -> List.length l = k | None -> false);
      if k = 1 then one_senv := Map.Poly.length senv;
      check
        (sprintf "k=%d: %d parameters, k times one member's %d" k
           (Map.Poly.length senv) !one_senv)
        (Map.Poly.length senv = k * !one_senv);
      check
        (sprintf "k=%d: holes distinct" k)
        (not
           (List.contains_dup (List.map holes ~f:fst)
              ~compare:Ident.tvar_compare));
      (* (b) *)
      let ((_, _, hard) as r) = relation_and_bounds ~soft:false gen in
      let a = Term.mk_var (Ident.Tvar "a") int in
      check
        (sprintf "k=%d: no self-loop at any parameter values" k)
        (Poly.equal (ask [ hard; at r a a ]) `Unsat);
      (* (c) *)
      let ((_, _, all) as r) = relation_and_bounds ~soft:true gen in
      let expected = if k = 1 then `Unsat else `Sat in
      check
        (sprintf "k=%d: the two-cycle (0,1),(1,0) %s" k
           (if k = 1 then "refused" else "held"))
        (Poly.equal
           (ask [ all; at r (num 0) (num 1); at r (num 1) (num 0) ])
           expected));
  (* (d) *)
  let gen, _ = template 1 in
  let xs, rel, all = relation_and_bounds ~soft:true gen in
  let mutant = (xs, Formula.or_of [ rel; rel ], all) in
  check "mutant with shared parameters holds no two-cycle"
    (Poly.equal
       (ask [ all; at mutant (num 0) (num 1); at mutant (num 1) (num 0) ])
       `Unsat);
  printf "dwf_union_template: ok %d, violations %d\n" !ok !bad;
  if !bad > 0 then exit 1
