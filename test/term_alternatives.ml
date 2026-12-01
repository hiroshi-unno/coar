(* Does placing a key's term alternatives at a subformula keep the clause's
   meaning?

   The strategy check substitutes a side's term-set strategy into its clauses:
   a Skolem key [K] with result [r] and terms [T] makes a clause the
   disjunction, over [t] in [T], of the clause with [K := t] and [r] renamed
   apart.  Done on the whole clause, a clause mentioning keys [K_1 .. K_m] has
   [prod |T_i|] alternatives.  The placement puts each key's disjunction at the
   smallest subformula, under [and]/[or] only, that holds every occurrence of
   the key and of its result variable, so that keys in unrelated parts of a
   clause no longer multiply.

   What is checked, per case: the placed clause and the whole-clause
   substitution have equivalent universal closures (Z3 is asked whether
   [(forall u. F_whole) <=> (forall u'. F_placed)] is valid, each over its own
   universals -- the fresh result variables differ between the two); and the
   number of alternatives is the one the case predicts.  A clause that
   mentions no key comes back unchanged.  One case builds a WRONG placement on
   purpose -- the key substituted into its own literal only, the rest of the
   clause keeping the result variable unrenamed -- and requires the
   equivalence check to report it, so that the check is shown able to fail.

   The formulas are built directly: the placement runs inside a strategy
   check, several stages into a solve, and no input states the clause it is
   given. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

module TA = MuStrat.Solver.TermAlternatives

let tv s = Ident.Tvar s
let int = T_int.SInt
let lint = Logic.IntTerm.SInt
let v name = Term.mk_var (tv name) int
let n k = T_int.mk_int (Z.of_int k)
let atom = Formula.mk_atom

(* [not K(args, r)], [K] an unknown of the clause *)
let key_lit key args r =
  Formula.mk_neg @@ atom
  @@ Atom.mk_pvar_app (Ident.Pvar key)
       (List.map (args @ [ r ]) ~f:(fun _ -> int))
       (List.map (args @ [ r ]) ~f:v)

(* a key over [arity] parameters whose terms are [y = p_i] for the listed
   parameter positions and [y = c] for the listed constants *)
let key_entry name ~arity ~params ~consts =
  let ps = List.init arity ~f:(fun i -> (tv (sprintf "p%d" (i + 1)), lint)) in
  let y = (tv "py", lint) in
  let yv = Logic.ExtTerm.mk_var (fst y) in
  let terms =
    List.map params ~f:(fun i ->
        Logic.BoolTerm.eq_of lint yv
          (Logic.ExtTerm.mk_var (fst (List.nth_exn ps i))))
    @ List.map consts ~f:(fun c ->
        Logic.BoolTerm.eq_of lint yv (Logic.ExtTerm.mk_int (Z.of_int c)))
  in
  (tv name, (ps @ [ y ], Set.Poly.of_list terms))

let senv_of names = Map.Poly.of_alist_exn (List.map names ~f:(fun x -> (tv x, lint)))

(* the whole-clause substitution, in the module's own terms: every key
   substituted at the root, in the strategy map's order *)
let whole strat (uni_senv, phi) =
  let fvs = Logic.ExtTerm.fvs_of phi in
  let is_key = Map.Poly.mem strat in
  let heads = MuStrat.Solver.ChoiceScope.heads ~uni_senv ~is_key (Logic.ExtTerm.nnf_of phi) in
  let inner =
    MuStrat.Solver.ClauseChoiceScope.inner_of_clause ~uni_senv ~is_key ~heads phi
  in
  Map.Poly.fold strat ~init:(uni_senv, TA.Leaf phi)
    ~f:(fun ~key ~data:(params, terms) (uni_senv, tree) ->
      if not (Set.mem fvs key) then (uni_senv, tree)
      else
        let ret =
          match
            Logic.ExtTerm.find phi ~f:(fun t ->
                Logic.Term.is_var_app t
                && Ident.tvar_equal (Logic.Term.pvar_of_atom t) key)
          with
          | Some t ->
              let _, args = Logic.Term.let_var_app t in
              fst (Logic.Term.let_var (List.last_exn args))
          | None -> assert false
        in
        TA.substitute ~uni_senv ~taken:fvs ~inner ~heads ~outside:Set.Poly.empty
          {
            TA.key;
            params;
            terms = Set.to_list terms;
            (* every key: [substitute] reads the footprint for the keys
               that may be nested in this one *)
            footprint = Set.Poly.of_list (ret :: Map.Poly.keys strat);
            all_keys = Map.Poly.keys strat;
            members = [];
            rows = [];
          }
          tree)

(* the unknowns a case's clauses apply, read as uninterpreted predicates *)
let preds =
  Map.Poly.of_alist_exn
    [ (tv "P", Logic.Sort.mk_fun [ lint; lint; Logic.BoolTerm.SBool ]) ]

let closure uni_senv tree =
  let phi = Logic.ExtTerm.to_old_fml preds uni_senv (TA.to_term tree) in
  Formula.forall
    (List.map (Map.Poly.to_alist uni_senv) ~f:(fun (x, s) ->
         (x, Logic.ExtTerm.to_old_sort s)))
    phi

let equivalent (u1, t1) (u2, t2) =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
      (LogicOld.get_fenv ())
      (Formula.mk_iff (closure u1 t1) (closure u2 t2))
  with
  | `Valid -> Some true
  | `Invalid _ -> Some false
  | _ -> None

let dedup _ terms = Set.to_list terms

let case name ~strat ~uni ~phi ~expect_placed ~expect_whole =
  let uni_senv = senv_of uni in
  let phi = Logic.ExtTerm.of_old_formula phi in
  let uw, tw = whole strat (uni_senv, phi) in
  let up, tp, nwhole = TA.of_clause ~dedup strat (uni_senv, phi) in
  let placed = TA.num_alternatives tp and wholes = TA.num_alternatives tw in
  if placed = expect_placed && wholes = expect_whole && nwhole = expect_whole
  then
    pass
      (sprintf "%s: %d alternatives placed, %d for the whole clause" name
         placed wholes)
  else
    fail
      (sprintf
         "%s: %d alternatives placed (expected %d), %d for the whole clause \
          (expected %d; the reported product %d)"
         name placed expect_placed wholes expect_whole nwhole);
  match equivalent (uw, tw) (up, tp) with
  | Some true -> pass (name ^ ": equivalent to the whole-clause substitution")
  | Some false -> fail (name ^ ": NOT equivalent to the whole-clause substitution")
  | None -> fail (name ^ ": Z3 did not decide the equivalence")


(* Second part.  Is the guarded clausal form ([Logic.BoolTerm.cnf_of_guarded]) equivalent to
   the ordinary one, and does it put the guard on the step clause?

   The guarded form replaces, at a conjunction [P /\ Y] whose part [P] has no
   unknown, each clause [C] of [Y] by [not P \/ C].  Per case, Z3 is asked
   whether the two clause sets (each read as the conjunction of its clauses,
   the unknowns as uninterpreted predicates) are equivalent pointwise, which
   implies that their universal closures are, and only where that fails
   whether the closures are equivalent.  On the integer-transition-system shape
   [U(x,y,z) \/ (x = z /\ x > 0 /\ not U(x+y, y-1, x+y))] it also asks that the
   clause holding [not U(..)] be true wherever the guard is false, which is
   what keeps a derivation from stepping out of a state where the move is not
   allowed.  Random formulas over two unknowns follow.  Two mutations must be
   reported: the guard put on the wrong side ([P] instead of [not P] on the step
   clause), and the predicate-free clause dropped. *)
module Guarded = struct
  let tv s = Ident.Tvar s
  let int = T_int.SInt
  let lint = Logic.IntTerm.SInt
  let v name = Term.mk_var (tv name) int
  let n k = T_int.mk_int (Z.of_int k)

  let papp name args =
    Formula.mk_atom
    @@ Atom.mk_pvar_app (Ident.Pvar name) (List.map args ~f:(fun _ -> int)) args

  let preds =
    Map.Poly.of_alist_exn
      [
        (tv "U", Logic.Sort.mk_fun [ lint; lint; lint; Logic.BoolTerm.SBool ]);
        (tv "V", Logic.Sort.mk_fun [ lint; Logic.BoolTerm.SBool ]);
        (tv "W", Logic.Sort.mk_fun [ lint; Logic.BoolTerm.SBool ]);
      ]

  let vars = [ "x"; "y"; "z" ]
  let uni_senv = Map.Poly.of_alist_exn (List.map vars ~f:(fun x -> (tv x, lint)))

  let closure phi =
    Formula.forall (List.map vars ~f:(fun x -> (tv x, int))) phi

  let of_clauses cls =
    Formula.and_of
    @@ List.map (Set.to_list cls) ~f:(fun (ps, ns, phi) ->
        Logic.ExtTerm.to_old_fml preds uni_senv
          (Clause.to_formula (uni_senv, ps, ns, phi)))

  (* each question in a context of its own, so that an answer to a quantified
     question does not depend on what a pooled context was asked before (one
     closure question was answered in 0.02 s or not within 10 s depending only
     on the questions other checks had asked ahead of it) *)
  let valid phi =
    match
      Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~fresh_solver:true
        ~id:None (LogicOld.get_fenv ()) phi
    with
    | `Valid -> Some true
    | `Invalid _ -> Some false
    | _ -> None

  let cnfs phi =
    let t = Logic.BoolTerm.nnf_of @@ Logic.ExtTerm.of_old_formula phi in
    ( Logic.BoolTerm.cnf_of preds uni_senv t,
      Logic.BoolTerm.cnf_of_guarded preds uni_senv t )

  (* Pointwise equivalence -- the two conjunctions agree at every value of
     [x, y, z] under every interpretation of the unknowns -- implies that
     their universal closures are equivalent, and it is a quantifier-free
     question (linear integer arithmetic with uninterpreted predicates), which
     Z3 decides.  The closure question alternates quantifiers once the iff is
     negated, and on some random cases neither a pooled Z3 context nor a
     fresh [z3 -T:120] nor cvc5 decides it, while another pooled history
     answered the very same query in 0.02 s: asking it first made the check's
     tally a draw on the solver's history.  The guarded form is pointwise
     equivalent by construction ([(P \/ R) /\ (not P \/ C \/ R)] against
     [(P \/ R) /\ (C \/ R)]), so the pointwise question is the one asked; the
     closure question is asked only when the pointwise one is not valid.  A
     mutation is shown not equivalent by [differ_under] below. *)
  let equivalent name c1 c2 =
    match
      match valid (Formula.mk_iff (of_clauses c1) (of_clauses c2)) with
      | Some true -> Some true
      | _ -> valid (Formula.mk_iff (closure (of_clauses c1)) (closure (of_clauses c2)))
    with
    | Some true -> pass (sprintf "%s: equivalent" name)
    | Some false -> fail (sprintf "%s: NOT equivalent" name)
    | None -> fail (name ^ ": Z3 did not decide")

  (* that the closures of [c1] and [c2] are NOT equivalent, shown at one
     interpretation of [U] over [a, b, c]: with [U] replaced by the witness the
     question is quantified linear integer arithmetic with no unknown, which Z3
     decides by quantifier elimination.  Asking the closure question with [U]
     uninterpreted, as the check did, is a quantified question with an
     uninterpreted predicate, and the in-process solver answers it with
     "incomplete quantifiers" or not within 10 s depending on what its context
     was asked before. *)
  let differ_under name c1 c2 ~witness:(wname, body) =
    let psub =
      Map.Poly.singleton (Ident.Pvar "U")
        (List.map [ "a"; "b"; "c" ] ~f:(fun x -> (tv x, int)), body)
    in
    let inst c = Formula.subst_preds psub (closure (of_clauses c)) in
    match
      ( valid (Formula.mk_iff (of_clauses c1) (of_clauses c2)),
        valid (Formula.mk_neg (Formula.mk_iff (inst c1) (inst c2))) )
    with
    | Some false, Some true ->
        pass (sprintf "%s: not equivalent, as expected (U := %s)" name wname)
    | Some true, _ -> fail (sprintf "%s: equivalent pointwise, but should not be" name)
    | _, Some false ->
        fail (sprintf "%s: U := %s does not tell the closures apart" name wname)
    | _ -> fail (name ^ ": Z3 did not decide")

  let case name phi =
    let plain, guarded = cnfs phi in
    (* the counts may differ: two clauses the plain form merges as one set
       element can differ once each carries its own guard *)
    printf "      %s: %d clauses plain, %d guarded\n" name (Set.length plain)
      (Set.length guarded);
    equivalent (name ^ " guarded vs plain") plain guarded;
    equivalent (name ^ " guarded vs formula")
      guarded
      (Set.Poly.singleton
         ( Set.Poly.empty,
           Set.Poly.empty,
           Logic.ExtTerm.of_old_formula phi ));
    (plain, guarded)

  let run () =
    let x = v "x" and y = v "y" and z = v "z" in
    let guard =
      Formula.and_of [ Formula.eq x z; Formula.gt x (n 0) ]
    in
    let step =
      Formula.mk_neg
      @@ papp "U"
           [ T_int.mk_add x y; T_int.mk_sub y (n 1); T_int.mk_add x y ]
    in
    let its = Formula.or_of [ papp "U" [ x; y; z ]; Formula.and_of [ guard; step ] ] in
    let _, guarded = case "ITS step" its in
    (* the clause holding [not U(..)] is true where the guard is false *)
    (match
       Set.find guarded ~f:(fun (_, ns, _) -> not (Set.is_empty ns))
     with
    | None -> fail "ITS step: no clause holds the step atom"
    | Some c -> (
        match
          valid
            (closure
               (Formula.mk_imply (Formula.mk_neg guard)
                  (of_clauses (Set.Poly.singleton c))))
        with
        | Some true -> pass "ITS step: the step clause holds where the guard fails"
        | _ -> fail "ITS step: the step clause is not guarded"));
    (* mutation 1: the guard on the wrong side ([P] instead of [not P]) *)
    let wrong =
      Set.Poly.map guarded ~f:(fun (ps, ns, phi) ->
          if Set.is_empty ns then (ps, ns, phi)
          else
            ( ps,
              ns,
              Logic.ExtTerm.of_old_formula guard ))
    in
    let plain, _ = cnfs its in
    (* [U(a, b, c) := not (a = c /\ a > 0 /\ b = 0)]: the plain closure is
       false at [(1, 0, 1)], whose step [(1, -1, 1)] is in [U], and the
       mutated one is true *)
    let a = v "a" and b = v "b" and c = v "c" in
    differ_under "mutation: guard on the wrong side" plain wrong
      ~witness:
        ( "not (a = c /\\ a > 0 /\\ b = 0)",
          Formula.mk_neg
            (Formula.and_of [ Formula.eq a c; Formula.gt a (n 0); Formula.eq b (n 0) ]) );
    (* mutation 2: the predicate-free clause dropped *)
    let dropped =
      Set.filter guarded ~f:(fun (_, ns, _) -> not (Set.is_empty ns))
    in
    (* [U := false]: the plain closure demands the guard everywhere, the
       mutated one only the step clause, which [U := false] satisfies *)
    differ_under "mutation: predicate-free clause dropped" plain dropped
      ~witness:("false", Formula.mk_false ());
    (* hand cases *)
    ignore
      (case "two guarded moves"
         (Formula.or_of
            [
              papp "V" [ x ];
              Formula.and_of
                [ Formula.gt x (n 0); Formula.mk_neg (papp "V" [ T_int.mk_sub x (n 1) ]) ];
              Formula.and_of
                [ Formula.lt x (n 0); Formula.mk_neg (papp "V" [ T_int.mk_add x (n 1) ]) ];
            ]));
    ignore
      (case "nested conjunction"
         (Formula.or_of
            [
              papp "V" [ x ];
              Formula.and_of
                [
                  Formula.gt x (n 0);
                  Formula.or_of
                    [
                      papp "W" [ T_int.mk_sub x (n 2) ];
                      Formula.and_of
                        [ Formula.gt x (n 5); Formula.mk_neg (papp "V" [ T_int.mk_sub x (n 1) ]) ];
                    ];
                ];
            ]));
    ignore
      (case "two pure parts, two atoms"
         (Formula.and_of
            [
              Formula.or_of [ Formula.geq y (n 0); papp "W" [ y ] ];
              Formula.gt x y;
              Formula.or_of [ papp "V" [ x ]; Formula.mk_neg (papp "W" [ x ]) ];
            ]));
    (* random formulas: depth-3 and/or trees over pure comparisons and literals
       of V and W *)
    Random.init 20261014;
    let terms = [ x; y; z; n 0; n 1; T_int.mk_add x y ] in
    let pick l = List.nth_exn l (Random.int (List.length l)) in
    let pure () =
      (pick [ Formula.gt; Formula.geq; Formula.eq; Formula.neq ]) (pick terms) (pick terms)
    in
    let lit () =
      let a = papp (pick [ "V"; "W" ]) [ pick terms ] in
      if Random.bool () then a else Formula.mk_neg a
    in
    let rec gen d =
      if d = 0 then if Random.int 3 = 0 then lit () else pure ()
      else
        let k = 2 + Random.int 2 in
        let parts = List.init k ~f:(fun _ -> gen (d - 1)) in
        if Random.bool () then Formula.and_of parts else Formula.or_of parts
    in
    for i = 1 to 25 do
      ignore (case (sprintf "random %d" i) (gen 3))
    done;

end


(* Do the primal's and the dual's Skolem keys of one name stand for the same
   quantifier block?  The two sides are linked only by key names: a key is
   named after its block's bound variable, a repeated name getting a suffix in
   traversal order, and the dual is built by a negation that reorders the
   operands of [and]/[or].  On the body
     [(forall n m. m > n \/ G n (m+1)) /\ (forall n m. m <= n \/ F (n+1) m)]
   the repeated [n]/[m] make the names positional, so without renaming the
   binders apart a key names the G-block on one side and the F-block on the
   other.  Checked: with [MuCLP.Problem.rename_canonically] applied first,
   every key present on both sides sits in a block applying the same
   predicates; without it, some key does not (the check is shown able to
   fail); the renamed problem is alpha-equivalent to the input under the
   predicate renaming; and a copy of the input with its predicates and bound
   variables renamed (and the bound variables of each block swapped) is
   renamed to the very same problem. *)
module KeyNames = struct
  module Q = MuCLP.Qelim.Make (struct
    let config =
      MuCLP.Qelim.Config.
        {
          verbose = false;
          elimination = SkolemPred;
          share_witnesses = No_witness_sharing;
          bool_witness = false;
          keep_pure_exists = false;
        }
  end)

  let app p args = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p)
      (List.map args ~f:(fun _ -> int)) args

  let body_fg ~quantified =
    let blk g p args =
      let phi = Formula.or_of [ g; app p args ] in
      if quantified then Formula.forall [ (tv "n", int); (tv "m", int) ] phi else phi
    in
    Formula.and_of
      [
        blk (Formula.mk_atom (T_int.mk_gt (v "m") (v "n"))) "G"
          [ v "n"; T_int.mk_add (v "m") (n 1) ];
        blk (Formula.mk_atom (T_int.mk_leq (v "m") (v "n"))) "F"
          [ T_int.mk_add (v "n") (n 1); v "m" ];
      ]

  let problem =
    let nm = [ (tv "n", int); (tv "m", int) ] in
    MuCLP.Problem.make
      [
        MuCLP.Pred.make Predicate.Nu (Ident.Pvar "F") nm (body_fg ~quantified:false);
        MuCLP.Pred.make Predicate.Mu (Ident.Pvar "G") nm (body_fg ~quantified:false);
        MuCLP.Pred.make Predicate.Nu (Ident.Pvar "P") [] (body_fg ~quantified:true);
      ]
      (app "P" [])

  (* every innermost quantifier block of [phi], as the predicates it applies *)
  let rec blocks phi =
    if Formula.is_and phi || Formula.is_or phi then
      let _, phi1, phi2, _ = Formula.let_binop phi in
      blocks phi1 @ blocks phi2
    else if Formula.is_forall phi then
      let _, body, _ = Formula.let_forall phi in
      if Formula.is_quantifier_free body then [ Formula.pvs_of body ] else blocks body
    else if Formula.is_exists phi then
      let _, body, _ = Formula.let_exists phi in
      if Formula.is_quantifier_free body then [ Formula.pvs_of body ] else blocks body
    else []

  (* key name -> the other predicates applied in the key's block, over P's body *)
  let keys_of muclp =
    (* [P], the third equation, by position: the renaming renames it *)
    let p_name = (List.nth_exn muclp.MuCLP.Problem.preds 2).MuCLP.Pred.name in
    let muclp, _ =
      Q.elim_exists ~conv_forall:true (muclp, (Map.Poly.empty, Map.Poly.empty))
    in
    let p =
      List.find_exn muclp.MuCLP.Problem.preds ~f:(fun pred ->
          Ident.pvar_equal pred.MuCLP.Pred.name p_name)
    in
    List.fold (blocks p.body) ~init:Map.Poly.empty ~f:(fun acc pvs ->
        let names = Set.Poly.map pvs ~f:Ident.name_of_pvar in
        let keys, others = Set.partition_tf names ~f:(String.is_prefix ~prefix:"FN_") in
        Set.fold keys ~init:acc ~f:(fun acc k ->
            Map.Poly.update acc k ~f:(function
              | None -> others
              | Some s -> Set.union s others)))

  (* the number of keys on both sides, and how many of them differ *)
  let compare muclp =
    let pk = keys_of muclp and dk = keys_of (MuCLP.Util.get_dual muclp) in
    let both = Set.inter (Map.Poly.key_set pk) (Map.Poly.key_set dk) in
    let differ =
      Set.count both ~f:(fun k ->
          not (Set.equal (Map.Poly.find_exn pk k) (Map.Poly.find_exn dk k)))
    in
    (Set.length both, Set.length (Map.Poly.key_set pk), differ)

  let norm phi =
    let c = ref 0 in
    Formula.str_of
    @@ Formula.aconv_tvar_norm
         (fun () -> incr c; Ident.Tvar ("#norm" ^ string_of_int !c))
         phi

  let run () =
    let apart = MuCLP.Problem.rename_canonically problem in
    let both, primal, differ = compare apart in
    if both = primal && both >= 4 && differ = 0 then
      pass (sprintf "renamed apart: all %d keys name the same block on both sides" both)
    else
      fail (sprintf "renamed apart: %d keys on both sides of %d, %d in different blocks"
              both primal differ);
    let both, primal, differ = compare problem in
    if differ > 0 || both < primal then
      pass (sprintf "not renamed: %d of %d keys name different blocks (the check can fail)"
              (differ + primal - both) primal)
    else fail "not renamed: no key mismatch found, the check cannot be seen to fail";
    (* back: the predicates by position, each equation's parameters to the
       input's *)
    let back =
      Map.Poly.of_alist_exn
      @@ List.map2_exn apart.preds problem.preds ~f:(fun q p ->
             (q.MuCLP.Pred.name, p.MuCLP.Pred.name))
    in
    let same =
      List.for_all2_exn problem.preds apart.preds ~f:(fun p q ->
          List.equal Stdlib.( = ) (List.map ~f:snd p.MuCLP.Pred.args)
            (List.map ~f:snd q.MuCLP.Pred.args)
          && String.(
               norm p.MuCLP.Pred.body
               = norm
                   (Formula.rename
                      (ren_of_sort_env_list q.MuCLP.Pred.args p.MuCLP.Pred.args)
                      (Formula.rename_pvars back q.MuCLP.Pred.body))))
      && String.(norm problem.query = norm (Formula.rename_pvars back apart.query))
    in
    if same then pass "the renamed problem is alpha-equivalent to the input"
    else fail "the renamed problem is not alpha-equivalent to the input";
    (* a renamed copy: F, G, P become Z, A, M (another name order), the
       parameters n, m become b, a, and every block binds m, n instead *)
    let pren =
      Map.Poly.of_alist_exn
        [ (Ident.Pvar "F", Ident.Pvar "Z"); (Ident.Pvar "G", Ident.Pvar "A");
          (Ident.Pvar "P", Ident.Pvar "M") ]
    in
    let tren =
      Map.Poly.of_alist_exn [ (tv "n", tv "b"); (tv "m", tv "a") ]
    in
    let copy =
      let swap = Map.Poly.of_alist_exn [ (tv "n", tv "m"); (tv "m", tv "n") ] in
      let rec swap_blocks phi =
        if Formula.is_and phi then
          let _, phi1, phi2, _ = Formula.let_binop phi in
          Formula.mk_and (swap_blocks phi1) (swap_blocks phi2)
        else if Formula.is_forall phi then
          let senv, body, _ = Formula.let_forall phi in
          Formula.forall
            (List.map senv ~f:(fun (x, s) -> (Map.Poly.find_exn swap x, s)))
            (Formula.rename swap body)
        else phi
      in
      MuCLP.Problem.make
        (List.map problem.preds ~f:(fun p ->
             {
               p with
               MuCLP.Pred.name = Map.Poly.find_exn pren p.MuCLP.Pred.name;
               args =
                 List.map p.args ~f:(fun (x, s) -> (Map.Poly.find_exn tren x, s));
               body =
                 Formula.rename_pvars pren
                   (if List.is_empty p.args then swap_blocks p.body
                    else Formula.rename tren p.body);
             }))
        (Formula.rename_pvars pren problem.query)
    in
    let canon_copy = MuCLP.Problem.rename_canonically copy in
    let printed muclp = MuCLP.Problem.str_of muclp in
    if String.(printed canon_copy = printed apart) then
      pass "a renamed copy of the input is renamed to the same problem"
    else
      fail
        (sprintf "a renamed copy is renamed differently:\n%s\nagainst\n%s"
           (printed canon_copy) (printed apart));
    if String.(printed copy <> printed problem) then
      pass "the renamed copy differs from the input as printed (the check can fail)"
    else fail "the renamed copy prints as the input: the check cannot fail"
end

(* Fourth part.  The restricted copies a timed-out check falls back to
   ([MuStrat.Solver.DemonicCopies]): each key's term set replaced by one of its
   terms.  Checked: the copies' shape and order (singletons of the key's own
   terms, pairwise distinct, at most the cap, a key's new terms first, a copy
   using a new term before one using none, nothing when no key has two terms,
   a product of 6^10 tuples cut at the cap); that each copy's clause implies
   the whole strategy's (Z3, universal closures), so a won copy would carry
   over and a refuted strategy refutes every copy; that a refuted copy's
   counter-play is a play against the restricted strategy -- Z3's model of
   the copy's negation makes the copy's clause false and sets the key's
   result to the copy's term -- while the whole strategy wins at that very
   position, so the play is no counter-play of the strategy and could not be
   read as a verdict; and that only an unsatisfiable answer carrying a
   counter-play is taken from a copy's check, every other answer (a win
   included) giving nothing. *)
module Demonic = struct
  module DC = MuStrat.Solver.DemonicCopies

  let term_y_minus k =
    Logic.ExtTerm.of_old_formula
      (atom (T_bool.mk_eq (v "py") (T_int.mk_sub (v "p1") (n k))))

  let run () =
    (* shape and order *)
    let k1 = key_entry "K1" ~arity:1 ~params:[] ~consts:[ 0; 1 ] in
    let k2 = key_entry "K2" ~arity:1 ~params:[] ~consts:[ 0; 7; 9 ] in
    let k3 = key_entry "K3" ~arity:1 ~params:[] ~consts:[ 5 ] in
    let strat = Map.Poly.of_alist_exn [ k1; k2; k3 ] in
    let fresh_term =
      Logic.BoolTerm.eq_of lint
        (Logic.ExtTerm.mk_var (tv "py"))
        (Logic.ExtTerm.mk_int Z.one)
    in
    let is_fresh key t =
      Ident.tvar_equal key (tv "K1") && Stdlib.(t = fresh_term)
    in
    let cs = DC.copies ~max:4 ~is_fresh strat in
    let singletons_of_own =
      List.for_all cs ~f:(fun c ->
          Map.Poly.for_alli c ~f:(fun ~key ~data:(_, ts) ->
              Set.length ts = 1
              && Set.is_subset ts ~of_:(snd (Map.Poly.find_exn strat key))))
    in
    let distinct =
      List.length
        (List.dedup_and_sort cs ~compare:(fun a b ->
             Stdlib.compare (Map.Poly.to_alist a) (Map.Poly.to_alist b)))
      = List.length cs
    in
    let uses_fresh c =
      Set.mem (snd (Map.Poly.find_exn c (tv "K1"))) fresh_term
    in
    let fresh_first =
      match List.findi cs ~f:(fun _ c -> not (uses_fresh c)) with
      | None -> true
      | Some (i, _) -> List.for_alli cs ~f:(fun j c -> j < i || not (uses_fresh c))
    in
    if
      List.length cs = 4 && singletons_of_own && distinct
      && (match cs with c :: _ -> uses_fresh c | [] -> false)
      && fresh_first
    then pass "demonic copies: 4 distinct singletons of the keys' own terms, new terms first"
    else fail "demonic copies: wrong shape or order";
    let single = Map.Poly.of_alist_exn [ k3 ] in
    if List.is_empty (DC.copies ~max:4 ~is_fresh single)
       && List.is_empty (DC.copies ~max:0 ~is_fresh strat)
    then pass "demonic copies: none when no key has two terms, none at cap 0"
    else fail "demonic copies: a copy where none is due";
    let big =
      Map.Poly.of_alist_exn
        (List.init 10 ~f:(fun i ->
             key_entry (sprintf "B%d" i) ~arity:1 ~params:[]
               ~consts:[ 0; 1; 2; 3; 4; 5 ]))
    in
    let t0 = Time_float.now () in
    let cb = DC.copies ~max:3 ~is_fresh:(fun _ _ -> false) big in
    let dt = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
    if List.length cb = 3 && Float.(dt < 1.) then
      pass "demonic copies: a 6^10 product cut at the cap at once"
    else fail (sprintf "demonic copies: %d copies of a 6^10 product in %.2f s" (List.length cb) dt);
    (* semantics: [r1 >= y \/ not K1(y, r1)], K1's terms [r = y] and [r = y - 1] *)
    let kname, (ps, _) = key_entry "K1" ~arity:1 ~params:[ 0 ] ~consts:[] in
    let terms =
      Set.Poly.of_list
        [
          Logic.ExtTerm.of_old_formula (atom (T_bool.mk_eq (v "py") (v "p1")));
          term_y_minus 1;
        ]
    in
    let strat1 = Map.Poly.of_alist_exn [ (kname, (ps, terms)) ] in
    let uni_senv = senv_of [ "y"; "r1" ] in
    let phi =
      Logic.ExtTerm.of_old_formula
        (Formula.or_of
           [ atom (T_int.mk_geq (v "r1") (v "y")); key_lit "K1" [ "y" ] "r1" ])
    in
    let full = whole strat1 (uni_senv, phi) in
    let copies = DC.copies ~max:4 ~is_fresh:(fun _ _ -> false) strat1 in
    if List.length copies = 2 then pass "demonic semantics: two copies"
    else fail (sprintf "demonic semantics: %d copies" (List.length copies));
    let valid phi =
      match
        Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
          (LogicOld.get_fenv ()) phi
      with
      | `Valid -> Some true
      | `Invalid _ -> Some false
      | _ -> None
    in
    let full_closure = closure (fst full) (snd full) in
    let refuted = ref 0 in
    List.iteri copies ~f:(fun i c ->
        let cu, ct = whole c (uni_senv, phi) in
        (match valid (Formula.mk_imply (closure cu ct) full_closure) with
        | Some true -> pass (sprintf "demonic semantics: copy %d implies the strategy" i)
        | _ -> fail (sprintf "demonic semantics: copy %d does not imply the strategy" i));
        let open_fml = Logic.ExtTerm.to_old_fml preds cu (TA.to_term ct) in
        match
          Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None
            (LogicOld.get_fenv ()) [ Formula.mk_neg open_fml ]
        with
        | `Unsat -> ()
        | `Sat model ->
            incr refuted;
            let sub =
              Map.Poly.of_alist_exn
              @@ List.filter_map model ~f:(fun ((x, _), t) ->
                  Option.map t ~f:(fun t -> (x, t)))
            in
            let at_model = Formula.subst sub open_fml in
            (match valid (Formula.mk_neg at_model) with
            | Some true -> pass (sprintf "demonic semantics: copy %d's play makes its clause false" i)
            | _ -> fail (sprintf "demonic semantics: copy %d's play does not make its clause false" i));
            (* the key's result is the copy's term at the play's position:
               [y - 1] (the only term whose clause can fail) *)
            let get x = Map.Poly.find sub (tv x) in
            let r_is_term =
              Map.Poly.existsi sub ~f:(fun ~key ~data ->
                  (not (Ident.tvar_equal key (tv "y")))
                  &&
                  match get "y" with
                  | Some y ->
                      Option.value ~default:false
                        (valid
                           (atom (T_bool.mk_eq data (T_int.mk_sub y (n 1)))))
                  | None -> false)
            in
            if r_is_term then
              pass (sprintf "demonic semantics: copy %d's play takes the copy's term" i)
            else fail (sprintf "demonic semantics: copy %d's play does not take the copy's term" i);
            (* the whole strategy wins at the play's position *)
            let y0 =
              match get "y" with Some t -> t | None -> n 0
            in
            let full_at =
              Formula.forall
                (List.filter_map (Map.Poly.to_alist (fst full)) ~f:(fun (x, s) ->
                     if Ident.tvar_equal x (tv "y") then None
                     else Some (x, Logic.ExtTerm.to_old_sort s)))
                (Formula.subst (Map.Poly.singleton (tv "y") y0)
                   (Logic.ExtTerm.to_old_fml preds (fst full) (TA.to_term (snd full))))
            in
            (match valid full_at with
            | Some true -> pass (sprintf "demonic semantics: the strategy wins where copy %d is refuted (no verdict)" i)
            | _ -> fail (sprintf "demonic semantics: the strategy does not win where copy %d is refuted" i))
        | _ -> fail (sprintf "demonic semantics: Z3 undecided on copy %d" i));
    if !refuted = 1 then pass "demonic semantics: exactly one copy refuted"
    else fail (sprintf "demonic semantics: %d copies refuted" !refuted);
    (* only an unsatisfiable answer with a counter-play is taken *)
    let cex = Formula.mk_false () in
    let taken =
      List.map
        [
          PCSP.Problem.Sat Map.Poly.empty;
          Unsat None;
          Unknown;
          Timeout;
          OutSpace [];
          Unsat (Some (External "x"));
        ]
        ~f:(fun s -> Option.is_some (DC.counter_play s))
    in
    if List.for_all taken ~f:not
       && Option.is_some (DC.counter_play (Unsat (Some (Formula cex))))
    then pass "demonic outcome: only a counter-play is taken; a win, undecided or play-less answer gives nothing"
    else fail "demonic outcome: an answer other than a counter-play is taken"
end

let () =
  (* Two existential blocks in two disjuncts of one body, as a Buechi
     fixpoint's dual gives: (A(r6,r7) \/ not K6 \/ not K7) \/ (B(r4,r5) \/ not
     K4 \/ not K5), conjoined with a key-free part; three terms per key.  The
     whole clause makes 3^4 alternatives.  The one-point placement puts each
     key at its block, one key inside each copy of the other, so a block
     counts 3 + 3 * 3 nodes' alternatives (nine leaves, as the 3^2 of one
     joint node), 24 in all. *)
  let strat3 =
    Map.Poly.of_alist_exn
      (List.map [ "K4"; "K5"; "K6"; "K7" ] ~f:(fun k ->
           key_entry k ~arity:2 ~params:[ 0; 1 ] ~consts:[ 0 ]))
  in
  let a =
    Formula.and_of
      [
        atom (T_int.mk_gt (v "r7") (n 42));
        atom (T_bool.mk_neq (v "r6") (n 0));
        Formula.or_of
          [
            atom (T_int.mk_gt (v "y") (n 32));
            atom (T_int.mk_gt (T_int.mk_add (v "x") (v "r6")) (v "r7"));
          ];
      ]
  in
  let b =
    Formula.and_of
      [
        Formula.or_of
          [ atom (T_int.mk_leq (v "r5") (n 42)); atom (T_bool.mk_eq (v "r4") (n 0)) ];
        atom (T_int.mk_geq (T_int.mk_add (v "y") (v "r5")) (n 3));
      ]
  in
  let yx = [ "y"; "x" ] in
  let body =
    Formula.and_of
      [
        Formula.or_of
          [
            a;
            key_lit "K6" yx "r6";
            key_lit "K7" yx "r7";
            b;
            key_lit "K4" yx "r4";
            key_lit "K5" yx "r5";
          ];
        atom (T_int.mk_geq (T_int.mk_sub (v "y") (n 1)) (v "x"));
      ]
  in
  case "two blocks in two disjuncts" ~strat:strat3
    ~uni:[ "y"; "x"; "r4"; "r5"; "r6"; "r7" ]
    ~phi:body ~expect_placed:24 ~expect_whole:81;
  (* Two keys whose results meet in one atom: nothing to separate, so the
     placement makes the same product. *)
  let strat2 =
    Map.Poly.of_alist_exn
      (List.map [ "K1"; "K2" ] ~f:(fun k ->
           key_entry k ~arity:1 ~params:[ 0 ] ~consts:[ 0 ]))
  in
  case "two keys sharing an atom" ~strat:strat2 ~uni:[ "y"; "r1"; "r2" ]
    ~phi:
      (Formula.or_of
         [
           atom (T_int.mk_gt (T_int.mk_add (v "r1") (v "r2")) (v "y"));
           key_lit "K1" [ "y" ] "r1";
           key_lit "K2" [ "y" ] "r2";
         ])
    ~expect_placed:4 ~expect_whole:4;
  (* A key whose result spans the operands of a conjunction, beside a
     disjunct that does not mention it: the key is placed at the component
     (the conjunction and its literal), the other disjunct stays outside. *)
  let strat1 =
    Map.Poly.of_alist_exn [ key_entry "K1" ~arity:1 ~params:[ 0 ] ~consts:[ 0; 7 ] ]
  in
  case "a key across a conjunction" ~strat:strat1 ~uni:[ "y"; "x"; "r1" ]
    ~phi:
      (Formula.or_of
         [
           Formula.and_of
             [ atom (T_int.mk_gt (v "r1") (n 0)); atom (T_int.mk_lt (v "r1") (v "y")) ];
           key_lit "K1" [ "y" ] "r1";
           atom (T_int.mk_gt (v "x") (n 3));
         ])
    ~expect_placed:3 ~expect_whole:3;
  (* A key local to one conjunct inside the scope of another key: with the
     one-point rule each key is placed where its result occurs, K2 inside its
     own disjunction and K1 at the conjunct reading it, 2 + 2 alternatives
     where the whole clause makes 2 * 2 copies of everything. *)
  case "a key nested in another's scope" ~strat:strat2 ~uni:[ "y"; "r1"; "r2" ]
    ~phi:
      (Formula.or_of
         [
           Formula.and_of
             [
               Formula.or_of
                 [ key_lit "K2" [ "y" ] "r2"; atom (T_int.mk_gt (v "r2") (v "y")) ];
               atom (T_int.mk_lt (v "r1") (n 5));
             ];
           key_lit "K1" [ "y" ] "r1";
         ])
    ~expect_placed:4 ~expect_whole:4;
  (* The shape of an integer transition system's initial clause: four
     nondeterministic draws N1..N4 (two terms each) at the top of the clause
     and a key X nested in two of them inside an inner disjunction, as a
     Skolemised inner universal gives; only N3 and N4 reach the unknown's
     application.  The one-point rule drops each key literal and substitutes
     the term for its result where the result occurs, so the draws that reach
     only predicate-free parts are placed there and the application is copied
     for N3 and N4 alone. *)
  let strat_its =
    Map.Poly.of_alist_exn
      (key_entry "X" ~arity:2 ~params:[ 0; 1 ] ~consts:[ 0 ]
      :: List.map [ "N1"; "N2"; "N3"; "N4" ] ~f:(fun k ->
             key_entry k ~arity:1 ~params:[] ~consts:[ 0; 1 ]))
  in
  let papp a b =
    atom (Atom.mk_pvar_app (Ident.Pvar "P") [ int; int ] [ v a; v b ])
  in
  case "a transition system's initial clause (one-point)" ~strat:strat_its
    ~uni:[ "x"; "r1"; "r2"; "r3"; "r4"; "rx" ]
    ~phi:
      (Formula.or_of
         [
           Formula.and_of
             [
               atom (T_int.mk_gt (v "r1") (n 0));
               atom (T_bool.mk_eq (v "r2") (n 1));
               Formula.or_of
                 [
                   key_lit "X" [ "r1"; "r2" ] "rx";
                   atom (T_int.mk_gt (v "rx") (v "x"));
                 ];
               papp "r3" "r4";
             ];
           key_lit "N1" [ "x" ] "r1";
           key_lit "N2" [ "x" ] "r2";
           key_lit "N3" [ "x" ] "r3";
           key_lit "N4" [ "x" ] "r4";
           atom (T_int.mk_gt (v "x") (n 10));
         ])
    ~expect_placed:22 ~expect_whole:48;
  (* A term not of the form [y = s] keeps the footprint placement. *)
  let strat_or =
    Map.Poly.of_alist_exn
      [
        (let name, (ps, _) = key_entry "K1" ~arity:1 ~params:[ 0 ] ~consts:[] in
         let y = Logic.ExtTerm.mk_var (fst (List.last_exn ps)) in
         ( name,
           ( ps,
             Set.Poly.of_list
               [
                 Logic.BoolTerm.or_of
                   [
                     Logic.BoolTerm.eq_of lint y (Logic.ExtTerm.mk_int Z.zero);
                     Logic.BoolTerm.eq_of lint y (Logic.ExtTerm.mk_int Z.one);
                   ];
                 Logic.BoolTerm.eq_of lint y (Logic.ExtTerm.mk_int (Z.of_int 7));
               ] ) ));
      ]
  in
  case "a term that is not an equation (footprint placement)" ~strat:strat_or
    ~uni:[ "y"; "r1" ]
    ~phi:
      (Formula.or_of
         [ atom (T_int.mk_gt (v "r1") (v "y")); key_lit "K1" [ "y" ] "r1" ])
    ~expect_placed:2 ~expect_whole:2;
  (* An existential with a universal of its own: [exists r. forall w. w <> r +
     1 \/ P(w, w)], the terms of the key [0] and [-2].  The choice is made at
     the binder, before [w], so the clause means [P(1, 1) \/ P(-1, -1)]; with
     [w] shared by the two copies it would be [forall w. (w <> 1 \/ P(w, w)) \/
     (w <> -1 \/ P(w, w))], which every [P] satisfies.  Both the placement and
     the whole-clause substitution must rename [w] apart per copy (and the
     one-point rule, which renames nothing, must not be taken). *)
  let strat_inner =
    Map.Poly.of_alist_exn [ key_entry "K1" ~arity:0 ~params:[] ~consts:[ 0; -2 ] ]
  in
  let uni_senv = senv_of [ "r1"; "w" ] in
  let phi =
    Logic.ExtTerm.of_old_formula
      (Formula.or_of
         [
           key_lit "K1" [] "r1";
           Formula.neq (v "w") (T_int.mk_add (v "r1") (n 1));
           atom (Atom.mk_pvar_app (Ident.Pvar "P") [ int; int ] [ v "w"; v "w" ]);
         ])
  in
  let intended =
    Formula.or_of
      [
        atom (Atom.mk_pvar_app (Ident.Pvar "P") [ int; int ] [ n 1; n 1 ]);
        atom (Atom.mk_pvar_app (Ident.Pvar "P") [ int; int ] [ n (-1); n (-1) ]);
      ]
  in
  let means name (u, t) =
    match
      Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
        (LogicOld.get_fenv ())
        (Formula.mk_iff (closure u t) intended)
    with
    | `Valid -> pass (name ^ " means the choice at the binder")
    | `Invalid _ -> fail (name ^ " lets the choice depend on a later universal")
    | _ -> fail (name ^ ": Z3 did not decide")
  in
  let before = Atomic.get TA.one_point_count in
  means "an inner universal, placed" (let u, t, _ = TA.of_clause ~dedup strat_inner (uni_senv, phi) in (u, t));
  if Atomic.get TA.one_point_count = before then
    pass "an inner universal: the one-point rule is not taken"
  else fail "an inner universal: the one-point rule was taken";
  means "an inner universal, whole clause" (whole strat_inner (uni_senv, phi));
  (* A clause mentioning no key comes back as it is. *)
  let phi0 =
    Logic.ExtTerm.of_old_formula
      (Formula.or_of
         [ atom (T_int.mk_gt (v "y") (n 0)); atom (T_int.mk_lt (v "y") (n 0)) ])
  in
  (match TA.of_clause ~dedup strat2 (senv_of [ "y" ], phi0) with
  | _, TA.Leaf t, 1 when Stdlib.(t == phi0) ->
      pass "a clause with no key is returned unchanged"
  | _ -> fail "a clause with no key is not returned unchanged");
  (* The check can fail: K1 substituted into its own literal only, with the
     other occurrence of its result left unrenamed, is a different clause.
     [r1 >= y \/ not K1(y, r1)] with K1's terms [y], [0], [7] holds at every
     [y] (take the term [y]), while the wrong placement leaves [r1] a free
     universal and fails at [r1 = y - 1]; it must be reported. *)
  let uni_senv = senv_of [ "y"; "r1" ] in
  let phi =
    Logic.ExtTerm.of_old_formula
      (Formula.or_of
         [ atom (T_int.mk_geq (v "r1") (v "y")); key_lit "K1" [ "y" ] "r1" ])
  in
  let uw, tw = whole strat1 (uni_senv, phi) in
  let wrong =
    match TA.of_nnf (Logic.ExtTerm.nnf_of phi) with
    | TA.Or [ l1; l2 ] ->
        let k =
          {
            TA.key = tv "K1";
            params = fst (Map.Poly.find_exn strat1 (tv "K1"));
            terms = Set.to_list (snd (Map.Poly.find_exn strat1 (tv "K1")));
            footprint = Set.Poly.of_list [ tv "K1"; tv "r1" ];
            all_keys = [ tv "K1" ];
            members = [];
            rows = [];
          }
        in
        let u, l2' = TA.substitute ~uni_senv ~taken:(Logic.ExtTerm.fvs_of phi) ~inner:(Hash_set.Poly.create ()) ~heads:Set.Poly.empty ~outside:Set.Poly.empty k l2 in
        Some (Map.Poly.set u ~key:(tv "r1") ~data:lint, TA.Or [ l1; l2' ])
    | _ -> None
  in
  (match wrong with
  | None -> fail "the wrong placement could not be built"
  | Some w -> (
      match equivalent (uw, tw) w with
      | Some false -> pass "a wrong placement is reported as not equivalent"
      | Some true -> fail "a wrong placement passes the equivalence check"
      | None -> fail "Z3 did not decide the wrong placement"));
  Guarded.run ();
  KeyNames.run ();
  Demonic.run ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
