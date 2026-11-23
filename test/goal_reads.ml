(* A goal example's body at the cells its own clause read, against the example.

   A candidate [phi] over cell columns is read back as
   [I(a, b, i, n) := forall ka kb. phi(i, n, ka, a[ka], kb, b[kb])], so a goal
   example [I(ta, tb, iv, n) => false] means
     EX:  exists ka kb. not phi(iv, n, ka, ta[ka], kb, tb[kb])
   and the synthesis constraint that stands for it is
     C_S: \/ over (ka, kb) in S of not phi(iv, n, ka, ta[ka], kb, tb[kb])
   for the set S of cell tuples the expansion offers.  [GoalReads] records,
   from the goal clause and the model the example came from, the indices the
   clause read, and [GoalReads.cells_at_reads] turns them into S.

   Pinned here, with Z3 deciding each formula (free variables universal):
   - recording: the goal clause of a two-array slice walk,
     [I(a, b, i, n) /\ 0 <= k < n /\ a[k] <> b[i + k] => false], at the model
     a = const 11798, b = const 11797, i = 8855, n = 1, k = 0, files one exact
     record under the example atom with reads a@0 and b@8855; a clause with a
     head is not recorded unless asked, and then not exact; a read under a
     binder and a predicate with no array record nothing;
   - the key of an atom is the key of its normal form, so a record made from
     the clause is found from the stored example;
   - with no record nothing is found for an atom, which is the switch-off path
     (the expansion itself is inside the synthesizer's functor and cannot be
     reached from here);
   - the exact record gives the single tuple (0, 8855) with the arrays' values
     there; a record from a clause with a head gives the default cells with
     the reads added; a union past the bound is refused;
   - C_S implies EX for every candidate tried, at the read tuple, at the
     default cells and at both together: no choice of cells makes the loop
     accept a candidate the example refutes;
   - the intended invariant [0 <= ka < n /\ kb = ka + i => va = vb] meets C_S at
     the read tuple and does NOT meet it at the default cells (0..5 per array),
     where the reachable state (const 11798, store (const 11797) 8855 11798,
     8855, 1) agrees with the example on every offered cell;
   - inheritance: a negative example derived through the step clause from a
     recorded goal example gets that record joined with the step's own reads,
     exact as its source was; its cells reject the derived example for the
     intended invariant, where the step's reads alone do not, and the
     constraint still implies the example for every candidate.
     dune build test/goal_reads.exe && ./_build/default/test/goal_reads.exe *)
open Core
open Ast
open Ast.LogicOld
module A = PCSatCommon.CellArray
module Q = PCSatCommon.CellQual
module G = PCSatCommon.GoalReads

let ok = ref 0
let bad = ref 0
let state = G.create ()

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let i n = T_int.mk_int (Z.of_int n)
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi
let const v = T_array.mk_const_array int int (i v)
let store a k v = T_array.mk_store int int a (i k) (i v)
let cells t = A.eval_array_expr ~params:Map.Poly.empty (Logic.ExtTerm.of_old_term t)
let var x s = Term.mk_var (Ident.Tvar x) s
let sel a k = T_array.mk_select int int a k

(* --- the goal clause and its instance ------------------------------------- *)
let pI = Ident.Pvar "I"
let sortsI = [ arr; arr; int; int ]
let a = var "a" arr and b = var "b" arr and iv = var "i" int and n = var "n" int
let k = var "k" int
let appI = Atom.mk_pvar_app pI sortsI [ a; b; iv; n ]

let goal_clause =
  Formula.or_of
    [
      Formula.mk_neg (Formula.mk_atom appI);
      Formula.lt k (T_int.zero ());
      Formula.geq k n;
      Formula.eq (sel a k) (sel b (T_int.mk_add iv k));
    ]

let ta = const 11798
let tb = const 11797
let sub =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "a", ta);
      (Ident.Tvar "b", tb);
      (Ident.Tvar "i", i 8855);
      (Ident.Tvar "n", i 1);
      (Ident.Tvar "k", i 0);
    ]

let example_atom = ExAtom.PApp ((pI, sortsI), [ ta; tb; i 8855; i 1 ])

(* a step clause with the same body: I(a, b, i, n) /\ a[n] = b[i + n] => I(a, b, i, n + 1) *)
let step_clause =
  Formula.or_of
    [
      Formula.mk_neg (Formula.mk_atom appI);
      Formula.neq (sel a n) (sel b (T_int.mk_add iv n));
      Formula.mk_atom (Atom.mk_pvar_app pI sortsI [ a; b; iv; T_int.mk_add n (T_int.one ()) ]);
    ]

let () =
  G.clear state;
  check "switch off: nothing found before anything is recorded"
    (List.is_empty (G.records_of_atom state example_atom));
  check "a clause with a head is not recorded unless asked"
    (G.record_instance state ~allow_step:false step_clause sub = 0);
  check "and nothing is filed" (G.size state = 0);
  let recorded = G.record_instance state ~allow_step:false goal_clause sub in
  check "the goal clause records one body atom" (recorded = 1);
  (match G.records_of_atom state example_atom with
  | [ r ] ->
      check "the record is exact" r.G.exact;
      let got =
        List.sort ~compare:Stdlib.compare
          (List.map r.G.reads ~f:(fun rd -> (rd.G.param, Z.to_int rd.G.index)))
      in
      check "the reads are a@0 and b@8855" (Stdlib.( = ) got [ (0, 0); (1, 8855) ])
  | rs -> check (sprintf "one record, got %d" (List.length rs)) false);
  check "the key of the normal form is the key of the atom"
    (Option.equal String.equal
       (G.key_of_atom (ExAtom.normalize example_atom))
       (G.key_of_atom example_atom));
  (* a read under a binder names a bound variable and is left out *)
  let j = var "j" int in
  let bound_read =
    Formula.or_of
      [
        Formula.mk_neg (Formula.mk_atom appI);
        Formula.forall [ (Ident.Tvar "j", int) ] (Formula.eq (sel a j) (T_int.zero ()));
      ]
  in
  let sub' = Map.Poly.set sub ~key:(Ident.Tvar "n") ~data:(i 2) in
  check "a read under a binder records nothing"
    (G.record_instance state ~allow_step:false bound_read sub' = 0);
  (* a predicate with no array *)
  let pJ = Ident.Pvar "J" in
  let x = var "x" int and y = var "y" int in
  let no_array =
    Formula.or_of
      [ Formula.mk_neg (Formula.mk_atom (Atom.mk_pvar_app pJ [ int; int ] [ x; y ])); Formula.leq x y ]
  in
  let subj = Map.Poly.of_alist_exn [ (Ident.Tvar "x", i 3); (Ident.Tvar "y", i 1) ] in
  check "a predicate with no array records nothing"
    (G.record_instance state ~allow_step:false no_array subj = 0);
  check "and has no record"
    (List.is_empty
       (G.records_of_atom state (ExAtom.PApp ((pJ, [ int; int ]), [ i 3; i 1 ]))));
  let other_state = G.create () in
  check "a fresh state cannot see another state's records"
    (List.is_empty (G.records_of_atom other_state example_atom));
  check "recording into a fresh state succeeds independently"
    (G.record_instance other_state ~allow_step:false goal_clause sub = 1);
  G.clear other_state;
  check "clearing one state leaves the other state intact"
    (List.length (G.records_of_atom state example_atom) = 1)

(* --- the cells ------------------------------------------------------------ *)
let paths = Q.array_paths sortsI
let pa = List.nth_exn paths 0
let pb = List.nth_exn paths 1

let default_cells_of arrays kk path =
  let c = Stdlib.List.assoc kk arrays in
  A.cell_tuples ~path c (A.level_candidates ~path ~extra:[] ~from_array:true ~witnesses:[] c)

let to_old t = Logic.ExtTerm.to_old_trm Map.Poly.empty Map.Poly.empty t

(* candidates over (i, n, ka, va, kb, vb) *)
let intended ~i ~n = function
  | [ ja; va; jb; vb ] ->
      Formula.mk_imply
        (Formula.and_of
           [ Formula.leq (T_int.zero ()) ja; Formula.lt ja n; Formula.eq jb (T_int.mk_add ja i) ])
        (Formula.eq va vb)
  | _ -> assert false

let value_rel ~i:_ ~n:_ = function
  | [ _; va; _; vb ] -> Formula.eq va vb
  | _ -> assert false

let zero_prefix ~i:_ ~n = function
  | [ ja; va; _; _ ] ->
      Formula.mk_imply
        (Formula.and_of [ Formula.leq (T_int.zero ()) ja; Formula.lt ja n ])
        (Formula.eq va (T_int.zero ()))
  | _ -> assert false

let index_bound ~i:_ ~n = function
  | [ ja; _; _; _ ] -> Formula.lt ja n
  | _ -> assert false

let looped ~i:_ ~n = function
  | [ ja; _; jb; _ ] -> Formula.or_of [ Formula.leq ja n; Formula.neq jb ja ]
  | _ -> assert false

let candidates =
  [
    ("intended", intended);
    ("value relation", value_rel);
    ("zero prefix", zero_prefix);
    ("index bound", index_bound);
    ("looped", looped);
  ]

(* C_S as the constraint the synthesizer builds for the goal example *)
let constraint_of ~ta ~tb ~iv ~n tuples cand =
  ignore (ta, tb);
  Formula.or_of
    (List.map tuples ~f:(fun tuple ->
         let cols =
           List.concat_map tuple ~f:(fun (is, v) -> List.map (is @ [ v ]) ~f:to_old)
         in
         Formula.mk_neg (cand ~i:(i iv) ~n:(i n) cols)))

(* EX: exists ka kb. not phi(...) *)
let example_of ~ta ~tb ~iv ~n cand =
  let ka = Ident.Tvar "ka" and kb = Ident.Tvar "kb" in
  let read p t kx = A.read_at_symbolic ~path:p (cells t) [ Term.mk_var kx int ] in
  Formula.exists
    [ (ka, int); (kb, int) ]
    (Formula.mk_neg
       (cand ~i:(i iv) ~n:(i n)
          [ Term.mk_var ka int; read pa ta ka; Term.mk_var kb int; read pb tb kb ]))

let tuples_or_empty = function A.Tuples ts -> ts | _ -> []

let () =
  let arrays = [ (0, cells ta); (1, cells tb) ] in
  let default_cells = default_cells_of arrays in
  let records = G.records_of_atom state example_atom in
  let at_reads = G.cells_at_reads ~paths ~arrays ~default_cells ~bound:64 records in
  let read_tuples = tuples_or_empty at_reads in
  check "exact record: one tuple" (List.length read_tuples = 1);
  (match read_tuples with
  | [ [ ([ ka ], va); ([ kb ], vb) ] ] ->
      check "exact record: the tuple is (0, 8855) with the arrays' values"
        (String.equal (Term.str_of (to_old ka)) "0"
        && String.equal (Term.str_of (to_old kb)) "8855"
        && String.equal (Term.str_of (to_old va)) "11798"
        && String.equal (Term.str_of (to_old vb)) "11797")
  | _ -> check "exact record: tuple shape" false);
  let default_tuples =
    tuples_or_empty (A.array_product ~bound:1000 [ default_cells 0 pa; default_cells 1 pb ])
  in
  check "default cells: 36 tuples" (List.length default_tuples = 36);
  (* a record from a clause with a head: the default cells with the reads added *)
  let extra = List.map records ~f:(fun r -> { r with G.exact = false }) in
  let extra_tuples =
    tuples_or_empty (G.cells_at_reads ~paths ~arrays ~default_cells ~bound:64 extra)
  in
  check "extra record: 6 x 7 tuples (0 already offered for a, 8855 added for b)"
    (List.length extra_tuples = 42);
  check "extra record: past a bound of 40 it is refused"
    (match G.cells_at_reads ~paths ~arrays ~default_cells ~bound:40 extra with
    | A.Over _ -> true
    | _ -> false);
  (* soundness: the constraint implies the example, for every cell set *)
  List.iter
    [ ("reads", read_tuples); ("default", default_tuples); ("both", read_tuples @ default_tuples) ]
    ~f:(fun (sname, tuples) ->
      List.iter candidates ~f:(fun (cname, cand) ->
          check
            (sprintf "%s/%s: the constraint implies the example" sname cname)
            (valid
               (Formula.mk_imply
                  (constraint_of ~ta ~tb ~iv:8855 ~n:1 tuples cand)
                  (example_of ~ta ~tb ~iv:8855 ~n:1 cand)))));
  (* completeness on this example *)
  check "reads: the intended invariant meets the constraint"
    (valid (constraint_of ~ta ~tb ~iv:8855 ~n:1 read_tuples intended));
  check "default: the intended invariant does not meet the constraint"
    (not (valid (constraint_of ~ta ~tb ~iv:8855 ~n:1 default_tuples intended)));
  (* why: the reachable state agrees with the example on every default cell *)
  let reach_b = store tb 8855 11798 in
  let agrees =
    List.for_all default_tuples ~f:(fun tuple ->
        match tuple with
        | [ _; ([ kb ], vb) ] ->
            let kb = to_old kb in
            valid (Formula.eq (sel reach_b kb) (to_old vb))
        | _ -> false)
  in
  check "default: a reachable state agrees with the example on all 36 cells" agrees;
  (* and the intended invariant holds of that state: it is in every solution *)
  check "the reachable state satisfies the intended invariant"
    (valid
       (Formula.forall
          [ (Ident.Tvar "ka", int); (Ident.Tvar "kb", int) ]
          (intended ~i:(i 8855) ~n:(i 1)
             [
               var "ka" int;
               sel ta (var "ka" int);
               var "kb" int;
               sel reach_b (var "kb" int);
             ])))

(* the resolver's case: a clause with a head, when asked, is recorded but not
   as exact, and only under the target atom *)
let () =
  G.clear state;
  let sub1 = Map.Poly.set sub ~key:(Ident.Tvar "n") ~data:(i 1) in
  check "a target that is not the body atom records nothing"
    (G.record_instance state ~target:"I(nothing)" ~allow_step:true step_clause sub1 = 0);
  let target = Option.value_exn (G.key_of_atom example_atom) in
  check "a clause with a head records when asked"
    (G.record_instance state ~target ~allow_step:true step_clause sub1 = 1);
  match G.records_of_atom state example_atom with
  | [ r ] ->
      check "and the record is not exact" (not r.G.exact);
      let got =
        List.sort ~compare:Stdlib.compare
          (List.map r.G.reads ~f:(fun rd -> (rd.G.param, Z.to_int rd.G.index)))
      in
      check "its reads are a@1 and b@8856" (Stdlib.( = ) got [ (0, 1); (1, 8856) ])
  | rs -> check (sprintf "one step record, got %d" (List.length rs)) false

(* inheritance: a negative example derived by resolving the step clause's head
   against a decided negative example takes that example's records, joined
   with the step's own reads.  Post state I(ta, tb, 8855, 2), recorded from the
   goal clause at k = 0 (exact, a@0 and b@8855); pre state I(ta, tb, 8855, 1),
   derived through the step clause, whose reads at the instance are a@1 and
   b@8856. *)
let () =
  G.clear state;
  let post_atom = ExAtom.PApp ((pI, sortsI), [ ta; tb; i 8855; i 2 ]) in
  let pre_atom = example_atom in
  let target = Option.value_exn (G.key_of_atom pre_atom) in
  let sub_pre = Map.Poly.set sub ~key:(Ident.Tvar "n") ~data:(i 1) in
  let own = G.instance_reads ~target step_clause sub_pre in
  check "instance reads: the step's reads at the instance are a@1 and b@8856"
    (Stdlib.( = )
       (List.sort ~compare:Stdlib.compare
          (List.map own ~f:(fun rd -> (rd.G.param, Z.to_int rd.G.index))))
       [ (0, 1); (1, 8856) ]);
  check "instance reads: a target no body atom has gives none"
    (List.is_empty (G.instance_reads ~target:"I(nothing)" step_clause sub_pre));
  check "instance reads: nothing is filed" (G.size state = 0);
  check "inherit: a source with no record gives nothing"
    (G.inherit_records state ~target ~from:[ post_atom ] ~own = 0 && G.size state = 0);
  let sub_post = Map.Poly.set sub ~key:(Ident.Tvar "n") ~data:(i 2) in
  check "the post state's goal record"
    (G.record_instance state ~allow_step:false goal_clause sub_post = 1);
  check "inherit: one record from the post state's one"
    (G.inherit_records state ~target ~from:[ post_atom ] ~own = 1);
  check "inherit: twice files nothing new"
    (G.inherit_records state ~target ~from:[ post_atom ] ~own = 1
    && List.length (G.records_of_atom state pre_atom) = 1);
  let records = G.records_of_atom state pre_atom in
  (match records with
  | [ r ] ->
      check "inherit: the exactness is the source's" r.G.exact;
      check "inherit: the reads are the source's and the step's"
        (Stdlib.( = )
           (List.sort ~compare:Stdlib.compare
              (List.map r.G.reads ~f:(fun rd -> (rd.G.param, Z.to_int rd.G.index))))
           [ (0, 0); (0, 1); (1, 8855); (1, 8856) ])
  | rs -> check (sprintf "inherit: one record, got %d" (List.length rs)) false);
  let arrays = [ (0, cells ta); (1, cells tb) ] in
  let default_cells = default_cells_of arrays in
  let tuples =
    tuples_or_empty (G.cells_at_reads ~paths ~arrays ~default_cells ~bound:64 records)
  in
  check "inherit: 2 x 2 tuples" (List.length tuples = 4);
  List.iter candidates ~f:(fun (cname, cand) ->
      check
        (sprintf "inherit/%s: the constraint implies the derived example" cname)
        (valid
           (Formula.mk_imply
              (constraint_of ~ta ~tb ~iv:8855 ~n:1 tuples cand)
              (example_of ~ta ~tb ~iv:8855 ~n:1 cand))));
  check "inherit: the intended invariant meets the constraint"
    (valid (constraint_of ~ta ~tb ~iv:8855 ~n:1 tuples intended));
  (* the same cells without the inherited witness: the step's reads alone *)
  let own_only =
    tuples_or_empty
      (G.cells_at_reads ~paths ~arrays ~default_cells ~bound:64
         [ { G.exact = true; reads = own } ])
  in
  check "the step's reads alone do not reject the derived example"
    (not (valid (constraint_of ~ta ~tb ~iv:8855 ~n:1 own_only intended)))

let () =
  printf "goal_reads: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
