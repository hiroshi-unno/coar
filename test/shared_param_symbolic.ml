(* The shared-parameter reading of an example clause, against the per-atom
   reading constraint generation otherwise makes of it.

   The template synthesizer reads each atom of a parametric example clause at
   its own truth-table row, with that atom's parameters grounded apart from
   the other atoms'.  For a sequence (or sort-variable) parameter the row's
   constant is free, so a qualifier about it is decided only when it holds for
   every value, and an undecided entry is read in the worst case: "may not be
   used" in a head, "may hold" in a body.  In [p(<7>, $5) => p(<>, $5)] a
   candidate whose body disjunct forces [len $5 = 2 /\ $5[0] = 0] and whose
   head disjunct needs [len $5 >= 1] satisfies the clause for every [$5], and
   the per-atom reading rejects it.

   [PCSatCommon.SharedParams.constraint_of] reads the atoms sharing a
   parameter exactly, with the parameter one universal variable, and removes
   the universal over the sequence by abstracting its length and its reads at
   literal indices.  Checked here, with a template of two disjuncts over eight
   qualifiers built the way constraint generation builds one -- a selector per
   (disjunct, qualifier), the hole of a decided entry [k >= 0] or [k <= 0], of
   an undecided one [k = 0] at a positive occurrence and [true] at a negative
   one, and the exact hole [(k > 0 => q) /\ (k < 0 => not q)] -- and each
   candidate given by fixing the selectors:
   - which parameters are shared, which atoms become symbolic, and that a
     clause with no shared sequence or sort-variable parameter gets no shared
     reading at all (constraint generation then builds today's constraint);
   - the intended candidate is rejected by the per-atom reading and accepted
     by the shared one;
   - two candidates that violate the clause (checked by asking z3 for a
     sequence satisfying the body and not the head) are rejected by both;
   - a candidate relying on a length being non-negative is accepted by both;
   - for every candidate: accepted by the per-atom reading implies accepted by
     the shared one, and accepted by the shared one implies the clause holds;
   - the shared constraint binds no sequence ([may_not_return] is false);
   - the same on the cell route's form of the clause, where the parameter has
     already been grounded at its per-parameter constant in both atoms;
   - a qualifier that compares two sequences makes the abstraction decline;
   - a read of a literal sequence past its length is bound universally, not
     left for the solver to choose: a recorded candidate that holds only in
     the model where [nth <5> 1 <> 0] is rejected, and a read of a literal at
     an index that is not a literal declines;
   - celled copies (cell columns past the declared arity) count as one atom:
     sharing only among one atom's copies gives no shared reading, and of an
     atom that does share, exactly one copy is read exactly, which still
     carries the link the intended candidate needs.
   Built directly: no input states the clause constraint generation builds.
     dune build test/shared_param_symbolic.exe && ./_build/default/test/shared_param_symbolic.exe *)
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

let si = T_seq.SSeq T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let var x s = Term.mk_var (Ident.Tvar x) s
let len = T_seq.mk_len T_int.SInt
let nth = T_seq.mk_nth T_int.SInt
let unit n = T_seq.mk_unit T_int.SInt (int n)
let empty = T_seq.mk_empty T_int.SInt
let pv = Ident.Pvar "p"
let sorts = [ si; si ]
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi

let sat phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty
      [ phi ]
  with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | _ -> None

(* qualifiers over the predicate's arguments [x1; x2] *)
let quals ~with_eq =
  let base =
    [
      (fun x1 _ -> Formula.eq (len x1) (int 1));
      (fun x1 _ -> Formula.eq (nth x1 (int 0)) (int 7));
      (fun _ x2 -> Formula.eq (len x2) (int 2));
      (fun _ x2 -> Formula.eq (nth x2 (int 0)) (int 0));
      (fun x1 _ -> Formula.eq (len x1) (int 0));
      (fun _ x2 -> Formula.geq (len x2) (int 1));
      (fun _ x2 -> Formula.geq (len x2) (int 3));
      (fun _ x2 -> Formula.geq (len x2) (int 0));
      (fun _ x2 -> Formula.eq x2 (T_seq.mk_concat T_int.SInt (unit 0) (unit 5)));
    ]
  in
  if with_eq then
    base
    @ [
        (fun _ x2 ->
          Formula.eq (nth x2 (T_int.mk_sub (len x2) (int 1))) (int 0));
      ]
  else base

let ndisj = 2
let key d q = Ident.Tvar (sprintf "#k_%d_%d" d q)

let temp_param_senv ~nq =
  Map.Poly.of_alist_exn
  @@ List.concat_map (List.init ndisj ~f:Fn.id) ~f:(fun d ->
      List.init nq ~f:(fun q -> (key d q, Logic.IntTerm.SInt)))

let kvar d q = Term.mk_var (key d q) T_int.SInt

let args_of = function
  | ExAtom.PApp (_, [ a; b ]) | ExAtom.PPApp (_, (_, [ a; b ])) -> (a, b)
  | _ -> failwith "args_of"

let cond_of = function ExAtom.PPApp ((_, c), _) -> c | _ -> Formula.mk_true ()

let guarded atom polarity t =
  let lit = if polarity then t else Formula.mk_neg t in
  let c = cond_of atom in
  if Formula.is_true c then lit else Formula.mk_imply c lit

(* the exact reading: each hole keeps its qualifiers symbolic *)
let exact_constr qs atom polarity =
  let a, b = args_of atom in
  let hole d =
    Formula.and_of
    @@ List.mapi qs ~f:(fun q f ->
        let phi = f a b in
        Formula.and_of
          [
            Formula.mk_imply (Formula.gt (kvar d q) (int 0)) phi;
            Formula.mk_imply
              (Formula.lt (kvar d q) (int 0))
              (Formula.mk_neg phi);
          ])
  in
  guarded atom polarity (Formula.or_of (List.init ndisj ~f:hole))

(* the per-atom reading: each qualifier decided at the atom's own row *)
let tt_constr qs atom polarity =
  let row = ExAtom.instantiate (ExAtom.normalize_params atom) in
  let a, b = args_of row in
  let rc = cond_of row in
  let value phi =
    if valid (Formula.mk_imply rc phi) then 1
    else if valid (Formula.mk_imply rc (Formula.mk_neg phi)) then -1
    else 0
  in
  let values = List.map qs ~f:(fun f -> value (f a b)) in
  let hole d =
    Formula.and_of
    @@ List.mapi values ~f:(fun q v ->
        match v with
        | 1 -> Formula.geq (kvar d q) (int 0)
        | -1 -> Formula.leq (kvar d q) (int 0)
        | _ ->
            if polarity then Formula.eq (kvar d q) (int 0)
            else Formula.mk_true ())
  in
  guarded atom polarity (Formula.or_of (List.init ndisj ~f:hole))

let atom_constr qs ~symbolic polarity atom =
  Logic.ExtTerm.of_old_formula
  @@ (if symbolic then exact_constr else tt_constr) qs atom polarity

(* the default strategy's grounding, as constraint generation does it *)
let ground _ = function
  | Logic.Sort.SVar _ | Logic.DatatypeTerm.SUS _ -> None
  | s -> Some (Logic.ExtTerm.mk_dummy s)

(* The clause assembled from per-atom shares ([~atom_slot]) against the
   whole-formula conversion and simplification it replaces: the same result
   when every share is computed, and again when every share is read back from
   its slot (the second run must hit). *)
let check_slots tag ~atom_constr ~nq an clause expected =
  let slots = Hashtbl.Poly.create () in
  let atom_slot ~symbolic polarity atom =
    ( atom_constr ~symbolic polarity atom,
      Some
        (Hashtbl.find_or_add slots (symbolic, polarity, atom)
           ~default:SP.new_slot) )
  in
  let run () =
    SP.constraint_of ~temp_param_senv:(temp_param_senv ~nq) ~ground
      ~atom_constr ~atom_slot an clause
  in
  check (tag ^ ": assembled from shares, the same constraint")
    (Stdlib.( = ) (run ()) expected);
  let _, _, hits0, _ = SP.check_counts () in
  check (tag ^ ": assembled from stored shares, the same constraint")
    (Stdlib.( = ) (run ()) expected);
  let _, _, hits1, _ = SP.check_counts () in
  check (tag ^ ": the stored shares are reused") (hits1 > hits0)

(* today's constraint: every atom at its own row, the parameters grounded *)
let per_atom_constr qs (clause : ExClause.t) =
  let phi =
    Formula.or_of
    @@ List.map (Set.to_list clause.positive) ~f:(fun a -> tt_constr qs a true)
    @ List.map (Set.to_list clause.negative) ~f:(fun a -> tt_constr qs a false)
  in
  let params = ExClause.params_of clause in
  let sub =
    Map.Poly.filter_map params ~f:(fun s ->
        Option.map
          (ground () (Logic.ExtTerm.of_old_sort s))
          ~f:(Logic.ExtTerm.to_old_trm Map.Poly.empty Map.Poly.empty))
  in
  let phi = Formula.subst sub phi in
  let kept =
    Map.Poly.to_alist
    @@ Map.Poly.filteri params ~f:(fun ~key ~data:_ ->
        not (Map.Poly.mem sub key))
  in
  if List.is_empty kept then phi else Formula.forall kept phi

(* a candidate: for each disjunct, the selector value of each qualifier *)
let fix nq cand phi =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.concat_map (List.init ndisj ~f:Fn.id) ~f:(fun d ->
        List.init nq ~f:(fun q ->
            ( key d q,
              int
                (Option.value ~default:0
                   (List.Assoc.find (List.nth_exn cand d) ~equal:( = ) q)) )))
  in
  Formula.subst sub phi

let cand_formula qs cand x1 x2 =
  Formula.or_of
  @@ List.map cand ~f:(fun d ->
      Formula.and_of
      @@ List.map d ~f:(fun (q, k) ->
          let phi = (List.nth_exn qs q) x1 x2 in
          if k > 0 then phi else Formula.mk_neg phi))

(* does the clause [p(b1, s) => p(h1, s)] fail for some sequence [s]? *)
let violated qs cand ~b1 ~h1 =
  let s = var "s" si in
  sat
    (Formula.and_of
       [ cand_formula qs cand b1 s; Formula.mk_neg (cand_formula qs cand h1 s) ])

let intended = [ [ (0, 1); (1, 1); (2, 1); (3, 1) ]; [ (4, 1); (5, 1) ] ]
let bad_len3 = [ [ (0, 1); (1, 1); (2, 1); (3, 1) ]; [ (4, 1); (6, 1) ] ]
let bad_free = [ [ (0, 1); (1, 1) ]; [ (4, 1); (5, 1) ] ]
let nonneg = [ [ (0, 1); (1, 1) ]; [ (4, 1); (7, 1) ] ]
let lit = [ [ (0, 1); (1, 1); (8, 1) ]; [ (4, 1); (5, 1) ] ]
let lit_bad = [ [ (0, 1); (1, 1); (8, 1) ]; [ (4, 1); (6, 1) ] ]

let candidates =
  [
    ("intended", intended, `Holds);
    ("bad_len3", bad_len3, `Fails);
    ("bad_free", bad_free, `Fails);
    ("nonneg", nonneg, `Holds);
    ("lit", lit, `Holds);
    ("lit_bad", lit_bad, `Fails);
  ]

let run_clause tag clause =
  let qs = quals ~with_eq:false in
  let nq = List.length qs in
  match SP.analyse clause with
  | None -> check (tag ^ ": a shared parameter is found") false
  | Some an -> (
      check (tag ^ ": one shared id") (Set.length an.SP.shared = 1);
      check (tag ^ ": both atoms symbolic") (Set.length an.SP.symbolic = 2);
      match
        SP.constraint_of ~temp_param_senv:(temp_param_senv ~nq) ~ground
          ~atom_constr:(atom_constr qs) an clause
      with
      | None -> check (tag ^ ": the shared reading is built") false
      | Some t ->
          check_slots tag ~atom_constr:(atom_constr qs) ~nq an clause (Some t);
          let shared =
            Logic.ExtTerm.to_old_fml Map.Poly.empty (temp_param_senv ~nq) t
          in
          check
            (tag ^ ": no sequence is bound")
            (not (Z3Smt.Z3interface.may_not_return shared));
          check
            (tag ^ ": the sequence is abstracted away")
            (not
               (Set.exists (Formula.term_sort_env_of shared) ~f:(fun (_, s) ->
                    Stdlib.( = ) s si)));
          check
            (tag ^ ": closed but for the selectors")
            (Set.for_all (Formula.tvs_of shared) ~f:(fun x ->
                 Map.Poly.mem (temp_param_senv ~nq) x));
          let today = per_atom_constr qs clause in
          (* accepted: the synthesis query, with the selectors fixed, is
             satisfiable -- a variable left free would be the solver's choice *)
          let accepts phi = Stdlib.( = ) (sat phi) (Some true) in
          List.iter candidates ~f:(fun (name, cand, expect) ->
              let acc_today = accepts (fix nq cand today) in
              let acc_shared = accepts (fix nq cand shared) in
              let viol = violated qs cand ~b1:(unit 7) ~h1:empty in
              check
                (sprintf "%s/%s: the oracle agrees with the expectation" tag
                   name)
                (Stdlib.( = ) viol
                   (Some (match expect with `Holds -> false | `Fails -> true)));
              check
                (sprintf "%s/%s: per-atom accepts => shared accepts" tag name)
                ((not acc_today) || acc_shared);
              check
                (sprintf "%s/%s: shared accepts => the clause holds" tag name)
                ((not acc_shared) || Stdlib.( = ) viol (Some false));
              match name with
              | "intended" ->
                  check (tag ^ "/intended: per-atom rejects") (not acc_today);
                  check (tag ^ "/intended: shared accepts") acc_shared
              | "lit" ->
                  check (tag ^ "/lit: per-atom rejects") (not acc_today);
                  check (tag ^ "/lit: shared accepts") acc_shared
              | "nonneg" ->
                  check (tag ^ "/nonneg: per-atom accepts") acc_today;
                  check (tag ^ "/nonneg: shared accepts") acc_shared
              | _ ->
                  check
                    (sprintf "%s/%s: shared rejects" tag name)
                    (not acc_shared)))

(* --- 1. the parametric clause p(<7>, $5) => p(<>, $5) --- *)
let p5 = var "$5" si
let senv5 = Map.Poly.singleton (Ident.Tvar "$5") si

let param_clause =
  ExClause.canon
    {
      ExClause.negative =
        Set.Poly.singleton
          (ExAtom.mk_ppapp (senv5, Formula.mk_true ()) pv sorts [ unit 7; p5 ]);
      positive =
        Set.Poly.singleton
          (ExAtom.mk_ppapp (senv5, Formula.mk_true ()) pv sorts [ empty; p5 ]);
    }

let () = run_clause "parametric" param_clause

(* --- 2. the cell route's form: both atoms already at the constant of $5 --- *)
let dummy5 = T_dt.mk_dummy_for (Ident.Tvar "$5") si

let celled_clause =
  ExClause.canon
    {
      ExClause.negative =
        Set.Poly.singleton (ExAtom.mk_papp pv sorts [ unit 7; dummy5 ]);
      positive = Set.Poly.singleton (ExAtom.mk_papp pv sorts [ empty; dummy5 ]);
    }

let () = run_clause "celled" celled_clause

(* A cell-route dummy without a source parameter of its own gets a helper
   variable.  That helper shares the clause namespace with ordinary source
   parameters. *)
let () =
  let dummy = T_dt.mk_dummy_for (Ident.Tvar "$shared-control") si in
  let (d, _), _ = Term.let_var dummy in
  let preferred = Ident.Tvar ("#shared_" ^ Ident.name_of_tvar d) in
  let analyse_with x =
    let args = [ dummy; Term.mk_var x si ] in
    let atom = ExAtom.mk_papp pv [ si; si ] args in
    SP.analyse
      (ExClause.canon
         {
           ExClause.negative = Set.Poly.singleton atom;
           positive = Set.Poly.singleton atom;
         })
  in
  (match analyse_with preferred with
  | None -> check "fresh dummy: collision clause is analysed" false
  | Some an ->
      let generated = Map.Poly.find_exn an.SP.renaming d in
      check "fresh dummy: generated name avoids the source"
        (not (Ident.tvar_equal generated preferred));
      check "fresh dummy: the shared dummy remains tracked"
        (Set.length an.SP.shared = 1 && Map.Poly.length an.SP.vars = 1));
  match analyse_with (Ident.Tvar "ordinary_shared_parameter") with
  | None -> check "fresh dummy: control clause is analysed" false
  | Some an ->
      check "fresh dummy: preferred spelling is retained"
        (Ident.tvar_equal (Map.Poly.find_exn an.SP.renaming d) preferred)

(* --- 3. clauses with nothing to share --- *)
let () =
  let senv1 = Map.Poly.singleton (Ident.Tvar "$1") si in
  let senv2 = Map.Poly.singleton (Ident.Tvar "$2") si in
  let unshared =
    ExClause.canon
      {
        ExClause.negative =
          Set.Poly.singleton
            (ExAtom.mk_ppapp
               (senv1, Formula.mk_true ())
               pv sorts
               [ unit 7; var "$1" si ]);
        positive =
          Set.Poly.singleton
            (ExAtom.mk_ppapp
               (senv2, Formula.mk_true ())
               pv sorts
               [ empty; var "$2" si ]);
      }
  in
  check "unshared: no shared reading" (Option.is_none (SP.analyse unshared));
  (* an integer parameter's row is a concrete point, the same in every atom,
     so sharing one loses nothing and is not read symbolically *)
  let ii = [ T_int.SInt; T_int.SInt ] in
  let senvi = Map.Poly.singleton (Ident.Tvar "$1") T_int.SInt in
  let xi = var "$1" T_int.SInt in
  let int_shared =
    ExClause.canon
      {
        ExClause.negative =
          Set.Poly.singleton
            (ExAtom.mk_ppapp (senvi, Formula.mk_true ()) pv ii [ int 7; xi ]);
        positive =
          Set.Poly.singleton
            (ExAtom.mk_ppapp (senvi, Formula.mk_true ()) pv ii [ int 0; xi ]);
      }
  in
  check "shared integer: no shared reading"
    (Option.is_none (SP.analyse int_shared));
  let ground_clause =
    ExClause.canon
      {
        ExClause.negative =
          Set.Poly.singleton (ExAtom.mk_papp pv sorts [ unit 7; unit 0 ]);
        positive =
          Set.Poly.singleton (ExAtom.mk_papp pv sorts [ empty; unit 0 ]);
      }
  in
  check "ground: no shared reading" (Option.is_none (SP.analyse ground_clause))

(* --- 4. a read at a non-literal index: the abstraction declines --- *)
let () =
  let qs = quals ~with_eq:true in
  let nq = List.length qs in
  match SP.analyse param_clause with
  | None -> check "decline: analysed" false
  | Some an ->
      let _, obs0, _ = SP.counts () in
      check "decline: the per-atom reading is kept"
        (Option.is_none
           (SP.constraint_of ~temp_param_senv:(temp_param_senv ~nq) ~ground
              ~atom_constr:(atom_constr qs) an param_clause));
      let _, obs1, _ = SP.counts () in
      check "decline: counted as an observation decline" (obs1 = obs0 + 1)

(* --- 5. two shared sequences compared with each other:
   p($4, $5) => p($5, $4), over [x1 = x2] and [len x1 = 1] --- *)
let () =
  let qs =
    [
      (fun x1 x2 -> Formula.eq x1 x2); (fun x1 _ -> Formula.eq (len x1) (int 1));
    ]
  in
  let nq = List.length qs in
  let p4 = var "$4" si in
  let senv45 =
    Map.Poly.of_alist_exn [ (Ident.Tvar "$4", si); (Ident.Tvar "$5", si) ]
  in
  let clause =
    ExClause.canon
      {
        ExClause.negative =
          Set.Poly.singleton
            (ExAtom.mk_ppapp (senv45, Formula.mk_true ()) pv sorts [ p4; p5 ]);
        positive =
          Set.Poly.singleton
            (ExAtom.mk_ppapp (senv45, Formula.mk_true ()) pv sorts [ p5; p4 ]);
      }
  in
  match SP.analyse clause with
  | None -> check "pair: analysed" false
  | Some an -> (
      check "pair: two shared ids" (Set.length an.SP.shared = 2);
      match
        SP.constraint_of ~temp_param_senv:(temp_param_senv ~nq) ~ground
          ~atom_constr:(atom_constr qs) an clause
      with
      | None -> check "pair: the shared reading is built" false
      | Some t ->
          check_slots "pair" ~atom_constr:(atom_constr qs) ~nq an clause (Some t);
          let shared =
            Logic.ExtTerm.to_old_fml Map.Poly.empty (temp_param_senv ~nq) t
          in
          check "pair: no sequence is bound"
            (not (Z3Smt.Z3interface.may_not_return shared));
          let today = per_atom_constr qs clause in
          let accepts phi = Stdlib.( = ) (sat phi) (Some true) in
          if Option.is_some (Sys.getenv "SP_DEBUG") then (
            print_endline ("SHARED " ^ Formula.str_of shared);
            print_endline ("TODAY " ^ Formula.str_of today));
          (* a disjunct using no qualifier is [true], so a one-disjunct
             candidate repeats its disjunct *)
          let equal_only = [ [ (0, 1) ]; [ (0, 1) ] ] in
          let equal_len = [ [ (0, 1); (1, 1) ]; [ (0, 1); (1, 1) ] ] in
          let len_only = [ [ (1, 1) ]; [ (1, 1) ] ] in
          check "pair/equal: per-atom rejects"
            (not (accepts (fix nq equal_only today)));
          check "pair/equal: shared accepts"
            (accepts (fix nq equal_only shared));
          (* holds only because equal sequences have equal lengths *)
          check "pair/equal and length: shared accepts"
            (accepts (fix nq equal_len shared));
          check "pair/length alone: shared rejects"
            (not (accepts (fix nq len_only shared))))

(* --- generic helpers for predicates of any arity: a qualifier reads the
   argument list, and a celled copy's cell columns follow the declared ones --- *)
let args_l = function
  | ExAtom.PApp (_, ts) | ExAtom.PPApp (_, (_, ts)) -> ts
  | _ -> failwith "args_l"

let exact_l qs atom polarity =
  let ts = args_l atom in
  let hole d =
    Formula.and_of
    @@ List.mapi qs ~f:(fun q f ->
        let phi = f ts in
        Formula.and_of
          [
            Formula.mk_imply (Formula.gt (kvar d q) (int 0)) phi;
            Formula.mk_imply
              (Formula.lt (kvar d q) (int 0))
              (Formula.mk_neg phi);
          ])
  in
  guarded atom polarity (Formula.or_of (List.init ndisj ~f:hole))

let tt_l qs atom polarity =
  let row = ExAtom.instantiate (ExAtom.normalize_params atom) in
  let ts = args_l row in
  let rc = cond_of row in
  let value phi =
    if valid (Formula.mk_imply rc phi) then 1
    else if valid (Formula.mk_imply rc (Formula.mk_neg phi)) then -1
    else 0
  in
  let values = List.map qs ~f:(fun f -> value (f ts)) in
  let hole d =
    Formula.and_of
    @@ List.mapi values ~f:(fun q v ->
        match v with
        | 1 -> Formula.geq (kvar d q) (int 0)
        | -1 -> Formula.leq (kvar d q) (int 0)
        | _ ->
            if polarity then Formula.eq (kvar d q) (int 0)
            else Formula.mk_true ())
  in
  guarded atom polarity (Formula.or_of (List.init ndisj ~f:hole))

let atom_constr_l qs ~symbolic polarity atom =
  Logic.ExtTerm.of_old_formula
  @@ (if symbolic then exact_l else tt_l) qs atom polarity

let per_atom_l qs (clause : ExClause.t) =
  let phi =
    Formula.or_of
    @@ List.map (Set.to_list clause.positive) ~f:(fun a -> tt_l qs a true)
    @ List.map (Set.to_list clause.negative) ~f:(fun a -> tt_l qs a false)
  in
  let params = ExClause.params_of clause in
  let sub =
    Map.Poly.filter_map params ~f:(fun s ->
        Option.map
          (ground () (Logic.ExtTerm.of_old_sort s))
          ~f:(Logic.ExtTerm.to_old_trm Map.Poly.empty Map.Poly.empty))
  in
  let phi = Formula.subst sub phi in
  let kept =
    Map.Poly.to_alist
    @@ Map.Poly.filteri params ~f:(fun ~key ~data:_ ->
        not (Map.Poly.mem sub key))
  in
  if List.is_empty kept then phi else Formula.forall kept phi

let accepts phi = Stdlib.( = ) (sat phi) (Some true)

(* does [phi] still contain a read of a sequence literal outside its length? *)
let has_open_literal_read phi =
  let found = ref false in
  Formula.iter_term phi ~f:(function
    | Term.FunApp (T_seq.SqNth _, [ sq; i ], _)
      when Option.is_some (Evaluator.seq_len_of sq)
           && Option.is_none (Evaluator.seq_index_in_range sq i) ->
        found := true
    | _ -> ());
  !found

(* --- 6. an out-of-range read of a literal sequence is not the solver's to
   choose.  The validator counterexample of a recorded run (iteration 9 of a
   Rust-derived slice loop), with each [Mut] pair spelled as two sequence
   arguments (current, final):
     p(<12,5>, <0,5>, $5, $4) /\ p(<11>, $1, $3, $2) => p(<5>, <5>, $5, $4)
   and the candidate the synthesizer returned twice,
     0 > -len c1 /\ 0 != nth c1 1 /\ 0 != len c1.
   At the head [nth <5> 1] is out of range, so the head literal fails in a
   model where that read is 0, and the clause is refuted there (the first body
   atom holds at its in-range reads, the second is undecided). --- *)
let () =
  let s4 = var "$4" si and s5' = var "$5" si in
  let s1 = var "$1" si and s2 = var "$2" si and s3 = var "$3" si in
  let senv =
    Map.Poly.of_alist_exn
      (List.map [ "$1"; "$2"; "$3"; "$4"; "$5" ] ~f:(fun x ->
           (Ident.Tvar x, si)))
  in
  let lit2 a b = T_seq.mk_concat T_int.SInt (unit a) (unit b) in
  let sorts4 = [ si; si; si; si ] in
  let pp ts = ExAtom.mk_ppapp (senv, Formula.mk_true ()) pv sorts4 ts in
  let clause =
    ExClause.canon
      {
        ExClause.negative =
          Set.Poly.of_list
            [ pp [ lit2 12 5; lit2 0 5; s5'; s4 ]; pp [ unit 11; s1; s3; s2 ] ];
        positive = Set.Poly.singleton (pp [ unit 5; unit 5; s5'; s4 ]);
      }
  in
  let c1 ts = List.hd_exn ts in
  let qs =
    [
      (fun ts -> Formula.gt (int 0) (T_int.mk_neg (len (c1 ts))));
      (fun ts -> Formula.eq (nth (c1 ts) (int 1)) (int 0));
      (fun ts -> Formula.eq (len (c1 ts)) (int 0));
    ]
  in
  let nq = List.length qs in
  match SP.analyse clause with
  | None -> check "oob: analysed" false
  | Some an -> (
      check "oob: $4 and $5 shared" (Set.length an.SP.shared = 2);
      check "oob: the first body atom and the head are symbolic"
        (Set.length an.SP.symbolic = 2);
      match
        SP.constraint_of ~temp_param_senv:(temp_param_senv ~nq) ~ground
          ~atom_constr:(atom_constr_l qs) an clause
      with
      | None -> check "oob: the shared reading is built" false
      | Some t ->
          check_slots "oob" ~atom_constr:(atom_constr_l qs) ~nq an clause (Some t);
          let shared =
            Logic.ExtTerm.to_old_fml Map.Poly.empty (temp_param_senv ~nq) t
          in
          if Option.is_some (Sys.getenv "SP_DEBUG") then
            print_endline ("OOB SHARED " ^ Formula.str_of shared);
          check "oob: no read of a literal out of range is left"
            (not (has_open_literal_read shared));
          check "oob: closed but for the selectors"
            (Set.for_all (Formula.tvs_of shared) ~f:(fun x ->
                 Map.Poly.mem (temp_param_senv ~nq) x));
          let today = per_atom_l qs clause in
          let recorded =
            [ [ (0, 1); (1, -1); (2, -1) ]; [ (0, 1); (1, -1); (2, -1) ] ]
          in
          let in_range = [ [ (0, 1) ]; [ (0, 1) ] ] in
          check "oob/recorded: per-atom rejects"
            (not (accepts (fix nq recorded today)));
          check "oob/recorded: shared rejects"
            (not (accepts (fix nq recorded shared)));
          (* the oracle: some model of the sequence theory falsifies the head
             literal, the reads being unconstrained *)
          check "oob/recorded: the head literal is not valid"
            (not
               (valid
                  (Formula.and_of
                     [
                       Formula.gt (int 0) (T_int.mk_neg (len (unit 5)));
                       Formula.mk_neg
                         (Formula.eq (nth (unit 5) (int 1)) (int 0));
                     ])));
          check "oob/in range: per-atom accepts"
            (accepts (fix nq in_range today));
          check "oob/in range: shared accepts"
            (accepts (fix nq in_range shared)))

(* --- 7. a read of a literal sequence at an index that is not a literal
   declines: [nth x1 (len x2)] at the head [p(<5>, $5)] is [nth <5> (len $5)],
   in range or not according to [$5] --- *)
let () =
  let qs =
    [
      (fun ts ->
        Formula.eq (nth (List.hd_exn ts) (len (List.nth_exn ts 1))) (int 0));
    ]
  in
  let nq = List.length qs in
  match SP.analyse param_clause with
  | None -> check "oob index: analysed" false
  | Some an ->
      check "oob index: the per-atom reading is kept"
        (Option.is_none
           (SP.constraint_of ~temp_param_senv:(temp_param_senv ~nq) ~ground
              ~atom_constr:(atom_constr_l qs) an param_clause))

(* --- 8. celled copies: [p] is declared with two arguments, and a copy
   carries one cell column after them --- *)
let arity_of v = if Ident.pvar_equal v pv then Some 2 else None
let csorts = [ si; si; T_int.SInt ]

let quals_l =
  List.map (quals ~with_eq:false) ~f:(fun f ts ->
      f (List.hd_exn ts) (List.nth_exn ts 1))

(* 8a: the only sharing is between copies of one atom *)
let () =
  let clause =
    ExClause.canon
      {
        ExClause.negative =
          Set.Poly.of_list
            (List.map [ 0; 1; 2 ] ~f:(fun c ->
                 ExAtom.mk_papp pv csorts [ unit 7; dummy5; int c ]));
        positive =
          Set.Poly.singleton (ExAtom.mk_papp pv csorts [ empty; unit 0; int 9 ]);
      }
  in
  check "copies only: no shared reading"
    (Option.is_none (SP.analyse ~arity_of clause))

(* 8b: an atom's copies share with another original: one exact copy per
   original, and the link still reaches the intended candidate *)
let () =
  let body =
    List.map [ 0; 1; 2 ] ~f:(fun c ->
        ExAtom.mk_papp pv csorts [ unit 7; dummy5; int c ])
  in
  let head = ExAtom.mk_papp pv csorts [ empty; dummy5; int 9 ] in
  let clause =
    ExClause.canon
      {
        ExClause.negative = Set.Poly.of_list body;
        positive = Set.Poly.singleton head;
      }
  in
  match SP.analyse ~arity_of clause with
  | None -> check "copies: analysed" false
  | Some an -> (
      check "copies: one shared id" (Set.length an.SP.shared = 1);
      let body_exact = Set.count an.SP.symbolic ~f:(fun (pol, _) -> not pol) in
      let head_exact = Set.count an.SP.symbolic ~f:(fun (pol, _) -> pol) in
      check "copies: one exact copy of the body atom" (body_exact = 1);
      check "copies: the head exact" (head_exact = 1);
      let nq = List.length quals_l in
      match
        SP.constraint_of ~temp_param_senv:(temp_param_senv ~nq) ~ground
          ~atom_constr:(atom_constr_l quals_l) an clause
      with
      | None -> check "copies: the shared reading is built" false
      | Some t ->
          check_slots "copies" ~atom_constr:(atom_constr_l quals_l) ~nq an clause (Some t);
          let shared =
            Logic.ExtTerm.to_old_fml Map.Poly.empty (temp_param_senv ~nq) t
          in
          let today = per_atom_l quals_l clause in
          List.iter candidates ~f:(fun (name, cand, expect) ->
              let acc_today = accepts (fix nq cand today) in
              let acc_shared = accepts (fix nq cand shared) in
              check
                (sprintf "copies/%s: per-atom accepts => shared accepts" name)
                ((not acc_today) || acc_shared);
              (match expect with
              | `Fails ->
                  check
                    (sprintf "copies/%s: shared rejects" name)
                    (not acc_shared)
              | `Holds -> ());
              match name with
              | "intended" | "lit" ->
                  check
                    (sprintf "copies/%s: per-atom rejects" name)
                    (not acc_today);
                  check (sprintf "copies/%s: shared accepts" name) acc_shared
              | _ -> ()))

let () =
  (* The observation variables share the formula's namespace.  A legal source
     variable may already have any preferred helper spelling; the abstraction
     must keep it distinct. *)
  let abstract tag seqs original source_vars preferred =
    match SP.abstract_observations seqs original with
    | None -> check (tag ^ ": abstraction is built") false
    | Some (phi, generated, premises) ->
        let result =
          Formula.forall (source_vars @ generated)
            (Formula.mk_imply (Formula.and_of premises) phi)
        in
        check (tag ^ ": original is not valid") (not (valid original));
        check (tag ^ ": abstraction remains not valid") (not (valid result));
        check (tag ^ ": generated names avoid the source")
          (List.for_all generated ~f:(fun (x, _) ->
               not
                 (List.exists source_vars ~f:(fun (y, _) ->
                      Ident.tvar_equal x y))));
        check (tag ^ ": preferred spelling is displaced")
          (not
             (List.exists generated ~f:(fun (x, _) ->
                  String.equal (Ident.name_of_tvar x) preferred)))
  in
  let s = Ident.Tvar "s" in
  let st = Term.mk_var s si in
  let seqs = Map.Poly.singleton s si in
  let lx = Ident.Tvar "#len_s" in
  abstract "fresh length" seqs
    (Formula.eq (len st) (Term.mk_var lx T_int.SInt))
    [ (lx, T_int.SInt) ] "#len_s";
  let nx = Ident.Tvar "#nth_s_0" in
  abstract "fresh element" seqs
    (Formula.eq (nth st (int 0)) (Term.mk_var nx T_int.SInt))
    [ (nx, T_int.SInt) ] "#nth_s_0";
  let t = Ident.Tvar "t" in
  let et = Term.mk_var t si in
  let bx = Ident.Tvar "#eq_s_t" in
  abstract "fresh sequence equality"
    (Map.Poly.of_alist_exn [ (s, si); (t, si) ])
    (Formula.mk_iff (Formula.eq st et) (Formula.of_bool_var bx))
    [ (bx, T_bool.SBool) ] "#eq_s_t";
  let preferred tag seqs phi name =
    match SP.abstract_observations seqs phi with
    | None -> check (tag ^ ": abstraction is built") false
    | Some (_, generated, _) ->
        check (tag ^ ": preferred spelling is retained")
          (List.exists generated ~f:(fun (x, _) ->
               String.equal (Ident.name_of_tvar x) name))
  in
  preferred "length control" seqs (Formula.geq (len st) (int 0)) "#len_s";
  preferred "element control" seqs
    (Formula.eq (nth st (int 0)) (int 1)) "#nth_s_0";
  preferred "sequence equality control"
    (Map.Poly.of_alist_exn [ (s, si); (t, si) ])
    (Formula.eq st et) "#eq_s_t"

let () =
  let before_profile, before_assembled, before_whole = SP.diagnostic_times () in
  let workers =
    List.init 8 ~f:(fun _ ->
        Domain.spawn (fun () ->
            for _ = 1 to 2_500 do
              SP.add_check_times ~assembled:1. ~whole:1.;
              Array.iteri before_profile ~f:(fun i _ ->
                  SP.add_profile_time i 1.)
            done))
  in
  List.iter workers ~f:Domain.join;
  let after_profile, after_assembled, after_whole = SP.diagnostic_times () in
  check "diagnostics: concurrent check timings are exact"
    (Float.equal (after_assembled -. before_assembled) 20_000.
    && Float.equal (after_whole -. before_whole) 20_000.);
  check "diagnostics: concurrent phase timings are exact"
    (Array.for_alli after_profile ~f:(fun i value ->
         Float.equal (value -. before_profile.(i)) 20_000.));
  let fired, obs, guard = SP.counts () in
  printf
    "shared_param_symbolic: %d ok, %d violations (built %d, declined %d+%d)\n"
    !ok !bad fired obs guard;
  if !bad > 0 then exit 1
