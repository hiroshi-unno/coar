(* Does a clause's disjunction about one cell come out as one qualifier, and is
   it evaluated as a whole?

   [CellQual.clause_cell_disjunctions] (behind the qualifier generator's
   [families.lift.clause_cell_disjunctions]) reads, per out-of-scope read index [j] and
   array [a], the disjunction of a clause's disjuncts that mention [j] and
   otherwise only the unknowns' arguments, lifted to [a]'s cell columns.
   Pinned here:

     (1) the two goal shapes it is for give the expected disjunction, compared
         by Z3 up to equivalence (after the normalisation the generator
         applies):
           chc-lia-lin-arr-0000_goal_variant_sat: #cidx < 0 \/ #cidx > N \/ #cidx = val \/ #cval = #cidx
           chc-lia-lin-arr-0033:          #cidx < 0 \/ #cidx >= 3 CC \/ minval <= #cval \/ #cval = 0
         and the premise written as an implication or a negated conjunction
         gives the same;
     (2) nothing is emitted when every disjunct about [j] also mentions a
         second out-of-scope variable, when fewer than two disjuncts mention
         [j], when the disjuncts sit under a binder, or when the only other
         disjunct reads a second array at [j];
     (3) the cell instantiation the template applies keeps the disjunction
         whole, and the truth table's value of the instantiated qualifier at
         random integer points equals Z3's.

   No benchmark can state this: an input records a problem, not the
   qualifiers derived from it.
     dune build test/clause_cell_disj.exe && ./_build/default/test/clause_cell_disj.exe *)
open Core
open Ast
open Ast.LogicOld
module TT = PCSatCommon.TruthTable
module CQ = PCSatCommon.CellQual

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let print _ = ()
let id = None
let fenv = FunEnv.mk_empty ()
let int = T_int.SInt
let arr = T_array.SArray (int, int)
let tv s = Ident.Tvar s
let v x = Term.mk_var (tv x) int
let av x = Term.mk_var (tv x) arr
let n k = T_int.from_int k
let at f a b = Formula.mk_atom (f a b)
let neg = Formula.mk_neg
let sel a j = T_array.mk_select int int a j
let valid phi = Z3Smt.Z3interface.is_valid ~id fenv phi
let normal q = Normalizer.normalize @@ Evaluator.simplify q

let iapp name args sorts =
  Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar name) sorts args)

let cidx = CQ.idx_term (tv "a")
let cval = CQ.val_term (tv "a") int

let lift ~bvars ~reads phi =
  List.map
    (CQ.clause_cell_disjunctions
       ~bvars:(Set.Poly.of_list (List.map bvars ~f:tv))
       ~reads phi)
    ~f:(fun (a, q) -> (a, normal q))

let equiv q q' = valid (Formula.mk_iff q q')

let expect_one name got want =
  match got with
  | [ (a, q) ] ->
      check (name ^ ": the array") (Ident.tvar_equal a (tv "a"));
      check
        (sprintf "%s: %s is equivalent to %s" name (Formula.str_of q)
           (Formula.str_of want))
        (equiv q want);
      check (name ^ ": a disjunction, not an atom") (not (Formula.is_atom q));
      Some q
  | l ->
      check (sprintf "%s: one qualifier, got %d" name (List.length l)) false;
      None

let read_a j = (tv "a", v j, sel (av "a") (v j))

(* chc-lia-lin-arr-0000_goal_variant_sat's goal:
   I(a, i, val, N) /\ 0 <= j /\ j <= N /\ N < i /\ j <> val /\ a[j] <> j => bot *)
let f12_bvars = [ "a"; "i"; "val"; "N" ]
let f12_app = iapp "I" [ av "a"; v "i"; v "val"; v "N" ] [ arr; int; int; int ]

let f12_premises =
  [
    at T_int.mk_leq (n 0) (v "j");
    at T_int.mk_leq (v "j") (v "N");
    at T_int.mk_lt (v "N") (v "i");
    neg (Formula.eq (v "j") (v "val"));
    neg (Formula.eq (sel (av "a") (v "j")) (v "j"));
  ]

let f12_clause = Formula.or_of (neg f12_app :: List.map f12_premises ~f:neg)

let f12_want =
  Formula.or_of
    [
      at T_int.mk_lt cidx (n 0);
      at T_int.mk_gt cidx (v "N");
      Formula.eq cidx (v "val");
      Formula.eq cval cidx;
    ]

(* chc-lia-lin-arr-0033's goal:
   I(a, i, CC, v1, v2, v3, minval) /\ not (i <= CC) /\ 0 <= i1 /\ i1 < 3 CC
   /\ not (minval <= a[i1] \/ a[i1] = 0) => bot *)
let a33_bvars = [ "a"; "i"; "CC"; "v1"; "v2"; "v3"; "minval" ]

let a33_app =
  iapp "I"
    [ av "a"; v "i"; v "CC"; v "v1"; v "v2"; v "v3"; v "minval" ]
    [ arr; int; int; int; int; int; int ]

let a33_clause =
  Formula.or_of
    [
      neg a33_app;
      at T_int.mk_leq (v "i") (v "CC");
      neg (at T_int.mk_leq (n 0) (v "i1"));
      neg (at T_int.mk_lt (v "i1") (T_int.mk_mul (n 3) (v "CC")));
      Formula.or_of
        [
          at T_int.mk_leq (v "minval") (sel (av "a") (v "i1"));
          Formula.eq (sel (av "a") (v "i1")) (n 0);
        ];
    ]

let a33_want =
  Formula.or_of
    [
      at T_int.mk_lt cidx (n 0);
      at T_int.mk_geq cidx (T_int.mk_mul (n 3) (v "CC"));
      at T_int.mk_leq (v "minval") cval;
      Formula.eq cval (n 0);
    ]

(* (1) the two shapes *)
let f12_q =
  expect_one "chc-lia-lin-arr-0000_goal_variant_sat"
    (lift ~bvars:f12_bvars ~reads:[ read_a "j" ] f12_clause)
    f12_want

let a33_q =
  expect_one "chc-lia-lin-arr-0033"
    (lift ~bvars:a33_bvars ~reads:[ read_a "i1" ] a33_clause)
    a33_want

let () =
  (* the premise as an implication, and as a negated conjunction *)
  let as_imply =
    Formula.mk_imply
      (Formula.and_of (f12_app :: f12_premises))
      (Formula.mk_false ())
  in
  ignore
    (expect_one "chc-lia-lin-arr-0000_goal_variant_sat as an implication"
       (lift ~bvars:f12_bvars ~reads:[ read_a "j" ] as_imply)
       f12_want
      : Formula.t option);
  let as_neg_and = neg (Formula.and_of (f12_app :: f12_premises)) in
  ignore
    (expect_one "chc-lia-lin-arr-0000_goal_variant_sat as a negated conjunction"
       (lift ~bvars:f12_bvars ~reads:[ read_a "j" ] as_neg_and)
       f12_want
      : Formula.t option);
  (* drop_constant_args puts 7 for val: the index column is compared to 7 *)
  let with7 =
    Formula.subst (Map.Poly.singleton (tv "val") (n 7)) f12_clause
  in
  ignore
    (expect_one "chc-lia-lin-arr-0000_goal_variant_sat with 7 for val"
       (lift ~bvars:[ "a"; "i"; "N" ] ~reads:[ read_a "j" ] with7)
       (Formula.subst (Map.Poly.singleton (tv "val") (n 7)) f12_want)
      : Formula.t option)

(* (2) nothing is emitted *)
let nothing name got =
  check
    (sprintf "%s: nothing emitted, got %d" name (List.length got))
    (List.is_empty got)

let () =
  let app = iapp "I" [ av "a"; v "n" ] [ arr; int ] in
  (* every disjunct about j also mentions the out-of-scope k *)
  nothing "a second out-of-scope variable"
    (lift ~bvars:[ "a"; "n" ] ~reads:[ read_a "j" ]
       (Formula.or_of
          [
            neg app;
            at T_int.mk_lt (v "j") (v "k");
            Formula.eq (sel (av "a") (v "j")) (v "k");
            at T_int.mk_lt (v "n") (n 0);
          ]));
  (* one disjunct about j, beside one about k as well *)
  nothing "one disjunct left beside a second out-of-scope variable"
    (lift ~bvars:[ "a"; "n" ] ~reads:[ read_a "j" ]
       (Formula.or_of
          [
            neg app;
            at T_int.mk_lt (v "j") (n 0);
            Formula.eq (sel (av "a") (v "j")) (v "k");
          ]));
  nothing "fewer than two disjuncts"
    (lift ~bvars:[ "a"; "n" ] ~reads:[ read_a "j" ]
       (Formula.or_of
          [
            neg app;
            Formula.eq (sel (av "a") (v "j")) (n 0);
            at T_int.mk_lt (v "n") (n 0);
          ]));
  nothing "under a binder"
    (lift ~bvars:[ "a"; "n" ] ~reads:[ read_a "j" ]
       (Formula.or_of
          [
            neg app;
            Formula.forall
              [ (tv "k", int) ]
              (Formula.or_of
                 [
                   at T_int.mk_lt (v "j") (v "k");
                   Formula.eq (sel (av "a") (v "j")) (n 0);
                   at T_int.mk_lt (v "j") (n 0);
                 ]);
          ]));
  let app2 = iapp "I" [ av "a"; av "b"; v "n" ] [ arr; arr; int ] in
  nothing "the other disjunct reads a second array at the index"
    (lift ~bvars:[ "a"; "b"; "n" ]
       ~reads:[ read_a "j"; (tv "b", v "j", sel (av "b") (v "j")) ]
       (Formula.or_of
          [
            neg app2;
            Formula.eq (sel (av "a") (v "j")) (sel (av "b") (v "j"));
            at T_int.mk_lt (v "j") (n 0);
          ]));
  (* an in-scope read index is not a cell index *)
  nothing "an in-scope index"
    (lift ~bvars:[ "a"; "n" ]
       ~reads:[ (tv "a", v "n", sel (av "a") (v "n")) ]
       (Formula.or_of
          [
            neg app;
            Formula.eq (sel (av "a") (v "n")) (n 0);
            at T_int.mk_lt (v "n") (n 0);
          ]))

(* (3) instantiated at a cell, the disjunction stays whole and the truth
   table's value equals Z3's *)
let () =
  Random.init 20261012;
  let try_shape name q others =
    match q with
    | None -> ()
    | Some q ->
        let c = tv "c" and w = tv "w" in
        let inst =
          CQ.instantiate
            ~cells:[ (tv "a", [ ([ Term.mk_var c int ], Term.mk_var w int) ]) ]
            q
        in
        (match inst with
        | [ q' ] ->
            check (name ^ ": instantiated whole") (not (Formula.is_atom q'));
            check
              (name ^ ": instantiation is the renaming")
              (equiv q'
                 (Formula.subst
                    (Map.Poly.of_alist_exn
                       [
                         (CQ.idx_of (tv "a"), Term.mk_var c int);
                         (CQ.val_of (tv "a"), Term.mk_var w int);
                       ])
                    q));
            let params = List.map (c :: w :: others) ~f:(fun x -> (x, int)) in
            let sorts = List.map params ~f:snd in
            let pvar = Ident.Pvar "P" in
            let t = TT.create_table () in
            TT.set_params t params;
            let agree = ref 0 in
            for _ = 1 to 60 do
              let args =
                List.map params ~f:(fun _ -> n (Random.int 21 - 10))
              in
              let atom = ExAtom.mk_papp pvar sorts args in
              let qi = TT.index_of_qual ~print ~id t fenv Map.Poly.empty q' in
              let ai = TT.index_of_atom ~print ~id t fenv Map.Poly.empty atom in
              let r = t.TT.cells.{qi, ai} in
              let ground =
                Formula.subst
                  (Map.Poly.of_alist_exn
                     (List.zip_exn (List.map params ~f:fst) args))
                  q'
              in
              let z3 = valid ground in
              if
                (r = TT.res_valid && z3)
                || (r = TT.res_invalid && not z3)
              then incr agree
              else
                check
                  (sprintf "%s: table %s, Z3 %b at %s" name
                     (TT.str_of_res r) z3 (Formula.str_of ground))
                  false
            done;
            check (sprintf "%s: 60 of 60 points agree" name) (!agree = 60)
        | l ->
            check
              (sprintf "%s: one instance, got %d" name (List.length l))
              false)
  in
  try_shape "chc-lia-lin-arr-0000_goal_variant_sat" f12_q [ tv "val"; tv "N" ];
  try_shape "chc-lia-lin-arr-0033" a33_q [ tv "CC"; tv "minval" ]

let () =
  printf "clause_cell_disj: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
