(* Three small pieces that decide what a cell candidate is refuted FOR, pinned
   directly because no benchmark can state any of them -- each is about the
   value a run builds from a model or from a clause, not about the input:

   - [FactExample.of_clause]: a fact clause [not phi => P(t)] becomes the
     positive example it already is, parametric in every variable and guarded
     by [not phi]; any other clause shape gives nothing.  The example is
     compared with the clause SEMANTICALLY -- the set of argument tuples it
     demands, [exists params. cond /\ u = t], against the clause's -- because
     the example's parameters are renamed canonically and a textual comparison
     would pin the renaming rather than the meaning.
   - [CellArray.varying_contents]: the contents of a varying dummy array.  Off,
     it must be what it always was (stored [seed + n], default 0).  Growing, the
     values scale with the round and alternate in sign, the default is nonzero
     with a sign alternating between instances, and every third instance gives
     all parameters the same array.
   - [RefutationCensus.classify]: whether array contents could have saved a
     refuted candidate -- a question about its index literals alone.

     dune build test/value_atom_examples.exe && ./_build/default/test/value_atom_examples.exe *)
open Core
open Ast
open Ast.LogicOld
module CA = PCSatCommon.CellArray
module FE = PCSatCommon.FactExample
module RC = PCSatCommon.RefutationCensus

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let ai = T_array.SArray (int, int)
let v name s = Term.mk_var (Ident.Tvar name) s

let valid phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
      [ Formula.mk_neg phi ]
  with
  | `Unsat -> true
  | _ -> false

(* ---- FactExample ---- *)
let pvar = Ident.Pvar "P"

let exi_senv =
  Map.Poly.singleton (Ident.Tvar "P")
    (Logic.Sort.mk_fun
       [ Logic.IntTerm.SInt; Logic.IntTerm.SInt; Logic.BoolTerm.SBool ])

let x = v "x" int
let y = v "y" int

let uni_senv =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "x", Logic.IntTerm.SInt); (Ident.Tvar "y", Logic.IntTerm.SInt);
    ]

let papp args = Atom.mk_pvar_app pvar [ int; int ] args
let head = papp [ x; T_int.mk_add y (T_int.one ()) ]

let clause ?(pos = [ head ]) ?(neg = []) phi : Clause.t =
  Clause.of_old_clause
    (uni_senv, Set.Poly.of_list pos, Set.Poly.of_list neg, phi)

(* the argument tuples [(u, w)] an example demands, as a formula in [u], [w] *)
let demanded_by_example (ex : ExClause.t) =
  match Set.to_list ex.ExClause.positive with
  | [ atm ] -> (
      let params, cond, a = ExAtom.to_old_formula_and_cond atm in
      match a with
      | Formula.Atom (Atom.App (Predicate.Var _, [ t1; t2 ], _), _) ->
          let body =
            Formula.and_of
              [ cond; Formula.eq (v "u" int) t1; Formula.eq (v "w" int) t2 ]
          in
          Some (Formula.exists (Map.Poly.to_alist params) body)
      | _ -> None)
  | _ -> None

let () =
  (* 1. a fact: x < 0 \/ P(x, y+1), i.e. x >= 0 => P(x, y+1) *)
  let phi = Formula.mk_atom (T_int.mk_lt x (T_int.zero ())) in
  (match FE.of_clause exi_senv (clause phi) with
  | None -> check "fact clause gives an example" false
  | Some ex -> (
      check "the example is a unit positive" (Set.is_empty ex.ExClause.negative);
      match demanded_by_example ex with
      | None -> check "the example's atom has P's two arguments" false
      | Some demanded ->
          let clause_side =
            Formula.exists
              [ (Ident.Tvar "x", int); (Ident.Tvar "y", int) ]
              (Formula.and_of
                 [
                   Formula.mk_atom (T_int.mk_geq x (T_int.zero ()));
                   Formula.eq (v "u" int) x;
                   Formula.eq (v "w" int) (T_int.mk_add y (T_int.one ()));
                 ])
          in
          check "the example demands exactly the clause's tuples"
            (valid (Formula.mk_iff demanded clause_side))));
  (* 2. a predicate in the premise: not a fact *)
  check "a clause with a body atom gives nothing"
    (Option.is_none (FE.of_clause exi_senv (clause ~neg:[ papp [ y; x ] ] phi)));
  (* 3. two heads: not a fact *)
  check "a clause with two heads gives nothing"
    (Option.is_none
       (FE.of_clause exi_senv (clause ~pos:[ head; papp [ y; y ] ] phi)));
  (* 4. a pure part that is true: the clause is satisfied outright *)
  check "a clause whose premise is false gives nothing"
    (Option.is_none (FE.of_clause exi_senv (clause (Formula.mk_true ()))));
  (* 5. no premise at all: every tuple *)
  match FE.of_clause exi_senv (clause (Formula.mk_false ())) with
  | None -> check "an unguarded fact gives an example" false
  | Some ex -> (
      match demanded_by_example ex with
      | None -> check "an unguarded fact's atom has two arguments" false
      | Some demanded ->
          check "an unguarded fact demands every tuple" (valid demanded))

(* ---- varying_contents ---- *)
let seed_of ~inst name =
  String.foldi name
    ~init:(1 + (13 * inst))
    ~f:(fun i acc c -> acc + ((Char.to_int c + i) % 7))

let () =
  let vs l = String.concat ~sep:"," (List.map l ~f:Int.to_string) in
  (* off: exactly what the dummy always held *)
  List.iter
    [ ("x1", 0); ("x2", 1); ("longer_name", 2) ]
    ~f:(fun (name, inst) ->
      let stored, default =
        CA.varying_contents ~growing:false ~round:7 ~inst ~name ~count:3
      in
      let s = seed_of ~inst name in
      check
        (sprintf "off: %s inst %d is [%s] default 0, got [%s] default %d" name
           inst
           (vs [ s; s + 1; s + 2 ])
           (vs stored) default)
        (List.equal Int.equal stored [ s; s + 1; s + 2 ] && default = 0));
  (* growing: scale, sign of the stored values, sign of the default *)
  List.iter [ 0; 1; 3 ] ~f:(fun round ->
      List.iter [ 0; 1 ] ~f:(fun inst ->
          let stored, default =
            CA.varying_contents ~growing:true ~round ~inst ~name:"x1" ~count:3
          in
          let s = seed_of ~inst "x1" in
          let want =
            [ s * (round + 1); -(s + 1) * (round + 1); (s + 2) * (round + 1) ]
          in
          check
            (sprintf "growing: round %d inst %d stores [%s], got [%s]" round
               inst (vs want) (vs stored))
            (List.equal Int.equal stored want);
          check
            (sprintf
               "growing: round %d inst %d default nonzero with sign %d, got %d"
               round inst
               (if inst = 0 then 1 else -1)
               default)
            (default <> 0 && Bool.equal (default > 0) (inst = 0))));
  (* the defaults of instances 0 and 1 lie on both sides of zero, so neither
     [a[j] <= 0] nor [a[j] >= 0] holds at an unstored index of both *)
  let _, d0 =
    CA.varying_contents ~growing:true ~round:2 ~inst:0 ~name:"x2" ~count:3
  in
  let _, d1 =
    CA.varying_contents ~growing:true ~round:2 ~inst:1 ~name:"x2" ~count:3
  in
  check "growing: the two instances' defaults have opposite signs" (d0 * d1 < 0);
  (* growth with the round *)
  let at r =
    fst (CA.varying_contents ~growing:true ~round:r ~inst:0 ~name:"x1" ~count:3)
  in
  check "growing: every stored value's magnitude grows with the round"
    (List.for_all2_exn (at 1) (at 4) ~f:(fun a b -> abs b > abs a));
  (* every third instance: one array for every parameter; the others: one per name *)
  let c name inst =
    CA.varying_contents ~growing:true ~round:1 ~inst ~name ~count:3
  in
  check "growing: instance 2 gives two parameters the same array"
    (Stdlib.( = ) (c "x1" 2) (c "some_other" 2));
  check "growing: instance 0 gives two parameters different arrays"
    (Stdlib.( <> ) (c "x1" 0) (c "x2" 0));
  check "off: instance 2 still gives two parameters different arrays"
    (Stdlib.( <> )
       (CA.varying_contents ~growing:false ~round:1 ~inst:2 ~name:"x1" ~count:3)
       (CA.varying_contents ~growing:false ~round:1 ~inst:2 ~name:"x2" ~count:3))

(* ---- RefutationCensus.classify ---- *)
let () =
  let a = v "a" ai and n = v "n" int in
  let ka = v "ka" int in
  let params = [ (Ident.Tvar "a", ai); (Ident.Tvar "n", int) ] in
  let forall body = Formula.forall [ (Ident.Tvar "ka", int) ] body in
  let rd = T_array.mk_select int int a ka in
  let lit t = Formula.mk_atom t in
  (* the array holds 1, which the value literals below are false or true at
     for their own reasons; the classification must not look at it *)
  let arr0 = T_array.mk_const_array int int (T_int.one ()) in
  let classify ~must_hold phi args =
    RC.classify ~id:None Map.Poly.empty ~must_hold (params, phi)
      (Formula.mk_true ()) args
  in
  let one = T_int.one () in
  let show = function
    | RC.About_values -> "values"
    | RC.About_indices -> "indices"
    | RC.Undecided -> "undecided"
  in
  let expect name got want =
    check
      (sprintf "%s: got %s, want %s" name (show got) (show want))
      (Stdlib.( = ) got want)
  in
  let parent_round = RC.report_round () in
  let child =
    Domain.spawn (fun () ->
        RC.report ~id:None Map.Poly.empty (Map.Poly.empty, Set.Poly.empty) [];
        RC.report_round ())
  in
  check "a child census advances its inherited round"
    (Domain.join child = parent_round + 1);
  check "a child census does not advance its parent's round"
    (RC.report_round () = parent_round);
  (* a positive at n = 1 refuting [forall ka. ka >= n]: cell 0 fails whatever
     the array holds *)
  expect "index-only candidate, positive"
    (classify ~must_hold:true (forall (lit (T_int.mk_geq ka n))) [ arr0; one ])
    RC.About_indices;
  (* [forall ka. a[ka] <= 0] refuted at a positive: only contents decide it *)
  expect "value-only candidate, positive"
    (classify ~must_hold:true
       (forall (lit (T_int.mk_leq rd (T_int.zero ()))))
       [ arr0; one ])
    RC.About_values;
  (* [forall ka. ka < 0 \/ a[ka] <= 0]: at every non-negative cell a disjunct
     with no false index literal remains, so contents could save it *)
  expect "mixed candidate, positive"
    (classify ~must_hold:true
       (forall
          (Formula.or_of
             [
               lit (T_int.mk_lt ka (T_int.zero ()));
               lit (T_int.mk_leq rd (T_int.zero ()));
             ]))
       [ arr0; one ])
    RC.About_values;
  (* a negative refuting a tautology over indices: no contents make it false *)
  expect "index tautology, negative"
    (classify ~must_hold:false
       (forall
          (Formula.or_of
             [
               lit (T_int.mk_geq ka (T_int.zero ()));
               lit (T_int.mk_lt ka (T_int.zero ()));
             ]))
       [ arr0; one ])
    RC.About_indices;
  (* a negative refuting [forall ka. a[ka] <= 5]: a larger value would do *)
  expect "value bound, negative"
    (classify ~must_hold:false
       (forall (lit (T_int.mk_leq rd (T_int.mk_int (Z.of_int 5)))))
       [ arr0; one ])
    RC.About_values

let () =
  printf "value_atom_examples: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
