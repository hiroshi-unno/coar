(* Does [SolutionTemplate.DisjunctionAssembly.assemble], fed each atom's share
   ([derive]), return the formula constraint generation computed for a whole
   example clause -- [reference]: the atoms' disjunction under the clause's
   parameters, grounded by a substitution, converted and simplified -- and is
   its string flag never [true] where that formula mentions the theory of
   strings?

   Cases (each compared with structural equality against [reference]):
   (a) comparisons that [simplify_or] groups into [true] across two atoms;
   (b) the same clause with a grounding substitution;
   (c) a negated conjunction beside a nested disjunction, and a parameter no
       atom mentions (dropped from the binders);
   (d) an atom whose body is a quantifier and another that simplifies to
       [false], so the simplified body is a single [Forall] and the clause's
       binders merge into it;
   (e) a string-sorted parameter and a string constant: the flag must be
       [false];
   (f) a template parameter beside the clause parameters, one atom shared by
       two clauses with different heads (the share is computed once and reused).
   Two mutants must each be caught by some case: the binder merge dropped,
   and [simplify_or] replaced by a plain disjunction. *)
open Core
open Ast
open Ast.Logic
open Common.Combinator
module DA = Synthesis.SolutionTemplate.DisjunctionAssembly

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let int = IntTerm.SInt
let tv s = Ident.Tvar s
let v name = Term.mk_var (tv name)
let n k = IntTerm.mk_int (Z.of_int k)
let temp_param_senv = Map.Poly.of_alist_exn [ (tv "z", int) ]

let stringy_whole phi =
  Set.exists (LogicOld.Formula.term_sort_env_of phi)
    ~f:(snd >> LogicOld.Term.is_string_sort)
  || Set.exists (LogicOld.Formula.funsyms_of phi) ~f:(function
       | LogicOld.T_string.StrConst _ -> true
       | _ -> false)

(* the assembly with [shell] or [simplify_or] replaced, for the mutants *)
let assemble_mutant ~merge ~group ~params (parts : DA.derived list) =
  let ftv = Set.Poly.union_list @@ List.map parts ~f:(fun d -> d.DA.fvs) in
  let bounds = List.filter params ~f:(fst >> Set.mem ftv) in
  let body =
    let u = Set.Poly.union_list @@ List.map parts ~f:(fun d -> d.DA.leaves) in
    if group then Evaluator.simplify_or u
    else LogicOld.Formula.or_of (Set.to_list u)
  in
  if merge then DA.shell bounds body
  else
    List.fold_right bounds ~init:body ~f:(fun (x, s) r ->
        LogicOld.Formula.mk_forall [ (x, ExtTerm.to_old_sort s) ] r)

let mutant1_caught = ref false
let mutant2_caught = ref false

let case name ~params ~sub terms =
  assert (DA.applicable terms);
  let expected = DA.reference ~temp_param_senv ~params ~sub terms in
  let parts = List.map terms ~f:(DA.derive ~temp_param_senv ~params ~sub) in
  let got, string_free = DA.assemble ~params parts in
  check (name ^ ": formula") (Stdlib.compare got expected = 0);
  check (name ^ ": string flag") ((not string_free) || not (stringy_whole expected));
  if name |> String.is_prefix ~prefix:"(e)" then
    check (name ^ ": flag false on strings") (not string_free);
  if
    Stdlib.compare (assemble_mutant ~merge:false ~group:true ~params parts) expected
    <> 0
  then mutant1_caught := true;
  if
    Stdlib.compare (assemble_mutant ~merge:true ~group:false ~params parts) expected
    <> 0
  then mutant2_caught := true;
  if !bad > 0 then
    printf "  %s\n  expected %s\n  got      %s\n" name
      (LogicOld.Formula.str_of expected)
      (LogicOld.Formula.str_of got)

let () =
  let xy = [ (tv "x", int); (tv "y", int) ] in
  let t1 = BoolTerm.or_of [ ExtTerm.geq_of (v "x") (n 0); ExtTerm.lt_of (v "y") (n 3) ] in
  let t2 =
    BoolTerm.neg_of
      (BoolTerm.and_of [ ExtTerm.eq_of int (v "x") (n 1); ExtTerm.gt_of (v "y") (n 2) ])
  in
  let t3 = ExtTerm.lt_of (v "x") (n 0) in
  case "(a) grouping to true" ~params:xy ~sub:None [ t1; t3 ];
  case "(a') grouping without true" ~params:xy ~sub:None
    [ ExtTerm.leq_of (v "x") (n 4); ExtTerm.geq_of (v "x") (n 4); t2 ];
  case "(b) grounded" ~params:xy
    ~sub:(Some (Map.Poly.singleton (tv "y") (n 0)))
    [ t1; t2; ExtTerm.gt_of (v "y") (v "x") ];
  case "(c) unused parameter" ~params:(xy @ [ (tv "u", int) ]) ~sub:None
    [ t2; t1 ];
  let q =
    BoolTerm.forall [ (tv "w", int) ] (ExtTerm.geq_of (v "w") (v "x"))
  in
  let contradiction =
    BoolTerm.and_of [ ExtTerm.gt_of (v "x") (n 0); ExtTerm.lt_of (v "x") (n 0) ]
  in
  case "(d) body becomes a Forall" ~params:xy ~sub:None [ q; contradiction ];
  let strp =
    [ (tv "s", StringTerm.SString); (tv "r", StringTerm.SString); (tv "x", int) ]
  in
  case "(e) string parameter" ~params:strp ~sub:None
    [ ExtTerm.eq_of StringTerm.SString (v "s") (v "r"); t3 ];
  case "(e) string constant" ~params:xy ~sub:None
    [
      ExtTerm.eq_of StringTerm.SString
        (Term.mk_con (StringTerm.StrConst "a"))
        (Term.mk_var (tv "z"));
      t3;
    ];
  let body = ExtTerm.geq_of (v "z") (v "x") in
  let shared = DA.derive ~temp_param_senv ~params:xy ~sub:None body in
  List.iter [ t3; t1 ] ~f:(fun head ->
      let terms = [ body; head ] in
      let expected = DA.reference ~temp_param_senv ~params:xy ~sub:None terms in
      let got, _ =
        DA.assemble ~params:xy
          [ shared; DA.derive ~temp_param_senv ~params:xy ~sub:None head ]
      in
      check "(f) shared body" (Stdlib.compare got expected = 0));
  check "mutant: binder merge dropped" !mutant1_caught;
  check "mutant: simplify_or replaced" !mutant2_caught;
  printf "disjunction assembly: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
