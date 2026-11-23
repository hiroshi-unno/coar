(* Does clause condensation drop exactly the literals it may?
 *
 * [ClauseOld.condense] removes a literal L2 when another literal L1 of the same polarity in the
 * same clause is an instance of it by a substitution for variables that occur in L2 and nowhere
 * else.  The clause is then equivalent to the clause without L2: those variables are universal
 * and private, so L2 contributes a disjunct [forall v'. L2], which implies its instance L1.
 * Every condition in that sentence is load-bearing, and each has a case here that a version
 * without it gets wrong:
 *   - the variables must be PRIVATE: one read by the pure part or another atom links the copy to
 *     the rest of the clause, and dropping it then weakens the clause's premises (a stronger
 *     clause, which can lose a solution);
 *   - the substitution must be CONSISTENT: Q(a, a) is not generalised by Q(x, y);
 *   - the two literals must have the SAME polarity: Q(a) as a premise and Q(x) as a head are not
 *     a copy of each other;
 *   - an UNKNOWN is never a private variable, since the clause does not quantify it;
 *   - the kept literal is an atom of the same predicate, so the last occurrence of a predicate is
 *     never removed.
 *
 * No benchmark can state this: the shape arises in intermediate resolvents of the predicate
 * eliminator, which nothing prints, so the clauses are built here.
 *
 * Build and run with
 *   dune build test/condense.exe && ./_build/default/test/condense.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let v name = Term.mk_var (Ident.Tvar name) T_int.SInt

let q args =
  Atom.mk_pvar_app (Ident.Pvar "Q")
    (List.map args ~f:(fun _ -> T_int.SInt))
    args

let r args =
  Atom.mk_pvar_app (Ident.Pvar "R")
    (List.map args ~f:(fun _ -> T_int.SInt))
    args

let gt0 t = Formula.gt t (T_int.zero ())
let set = Set.Poly.of_list
let no_unknowns = Set.Poly.empty

let run ?(unknowns = no_unknowns) ps ns phi =
  let ps', ns', _ = ClauseOld.condense ~unknowns (set ps, set ns, phi) in
  (ps', ns')

let same a b = Set.equal a (set b)

(* The optional new-term body pass must instantiate clause universals only. *)
let body_scope_controls () =
  let module P = Preprocessing.Preprocessor.Make (struct
    let config = Preprocessing.Preprocessor.Config.make true false 0 0 false
  end) in
  let si = T_int.SInt in
  let li = Logic.ExtTerm.of_old_sort si in
  let pred = Ident.Pvar "body_scope_P" in
  let atom t = Atom.mk_pvar_app pred [si] [t] in
  let zero = T_int.zero () and one = T_int.one () in
  let f = Ident.Tvar "body_scope_f" and g = Ident.Tvar "body_scope_g" in
  let ft name = Term.mk_fvar_app name [si] si [zero] in
  let exi = Map.Poly.singleton (Ident.pvar_to_tvar pred)
    (Logic.Sort.mk_fun [li; Logic.BoolTerm.SBool]) in
  let apply uni atoms =
    let clause = Clause.of_old_clause
      (uni,Set.Poly.empty,set atoms,Formula.mk_false ()) in
    P.drop_implied_body_atoms_of_clause exi clause
  in
  let _,_,heads,_ = apply Map.Poly.empty [atom (ft f);atom (ft g)] in
  check "body drop keeps independent background function heads"
    (Set.length heads = 2);
  let x = Ident.Tvar "body_scope_x" in
  let uni = Map.Poly.singleton x li in
  let _,_,heads,_ = apply uni [atom (Term.mk_var x si);atom zero] in
  check "body drop still instantiates a private scalar universal"
    (Set.length heads = 1);
  (* Independent pinned interpretation f(0)=0,g(0)=1,P(t)=(t<>0).
     The two-premise goal holds; dropping P(f(0)) makes it false. *)
  let p t = Formula.neq t zero in
  let original = Formula.mk_neg (Formula.mk_and (p zero) (p one)) in
  let wrong = Formula.mk_neg (p one) in
  let decide phi = Z3Smt.Z3interface.check_sat ~timeout:(Some 5000)
    ~id:None Map.Poly.empty [Formula.mk_neg phi] in
  check "pinned background model satisfies the original goal"
    (match decide original with `Unsat -> true | _ -> false);
  check "pinned background model refutes a one-premise mutant"
    (match decide wrong with `Sat _ -> true | _ -> false)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--body-scope-only") then (
    body_scope_controls ();
    printf "body atom scope: %d ok, %d violations\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1))

(* Append before test/condense.ml main and invoke from its main runner.
   No pre-repair execution made. The independent semantic witness is Q(t):=t<>0:
   forall x. Q(x) or Q(0) or x=0 holds, and not Q(0) holds.
   Dropping Q(x) makes forall x. Q(0) or x=0 false at x=1. *)
let condense_local_predicate_scope_tests () =
  let x = Ident.Tvar "local_raw_x" in
  let xp = Ident.tvar_to_pvar x in
  let tx = Term.mk_var x T_int.SInt in
  let zero = T_int.zero () in
  let local : Formula.t Formula.def =
    {kind=Predicate.MuOrNu;name=xp;args=[];body=Formula.mk_true ()} in
  let phi = Formula.mk_letrec [local] (Formula.eq tx zero) in
  check "local predicate declaration retains independent raw scalar tvs"
    (Set.mem (Formula.tvs_of phi) x);
  check "local predicate declaration retains independent raw scalar fvs"
    (Set.mem (Formula.fvs_of phi) x);
  let fixed = Predicate.Fixpoint {local with body=Formula.eq tx zero} in
  check "fixpoint self predicate retains independent raw scalar tvs"
    (Set.mem (Predicate.tvs_of fixed) x);
  let heads = [q [tx];q [zero]] in
  let ps, _ = run heads [] phi in
  check "raw scalar in local-predicate pure part prevents head condensation"
    (same ps heads);
  let _, ns = run [] heads phi in
  check "raw scalar in local-predicate pure part prevents premise condensation"
    (same ns heads);
  let clause : ClauseOld.t =
    (Map.Poly.singleton x Logic.IntTerm.SInt, Set.Poly.empty, Set.Poly.empty, phi) in
  let reduced,_,_,_ = ClauseOld.reduce_sort_map clause in
  check "sort-map reduction keeps scalar read through local predicate scope"
    (Map.Poly.mem reduced x);
  let reduced_shared,_,_,_ = (ClauseOld.reduce_sort_map_shared ()) clause in
  check "shared sort-map reduction keeps scalar read through local predicate scope"
    (Map.Poly.mem reduced_shared x);
  let local_call = Formula.mk_letrec [local]
    (Formula.mk_atom (Atom.mk_pvar_app xp [] [])) in
  check "local predicate reference remains bound and has no raw scalar dependency"
    (Set.is_empty (Formula.tvs_of local_call)
     && not (Set.mem (Formula.pvs_of local_call) xp))


let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--local-predicate-scope-only") then (
    condense_local_predicate_scope_tests ();
    printf "local_predicate_condense: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  let x = v "x" and y = v "y" and a = v "a" and b = v "b" in

  (* x is read by the pure part, a only by the second atom *)
  let _, ns = run [] [ q [ x; y ]; q [ a; y ] ] (gt0 x) in
  check "a premise generalising another by a private variable is dropped"
    (same ns [ q [ x; y ] ]);

  (* the shape the eliminator leaves: the private variable stands for a whole subterm *)
  let _, ns =
    run [] [ q [ T_int.mk_add x (T_int.one ()); y ]; q [ a; y ] ] (gt0 x)
  in
  check "a private variable is bound to a compound term"
    (same ns [ q [ T_int.mk_add x (T_int.one ()); y ] ]);

  let _, ns =
    run [] [ q [ x; y ]; q [ a; y ] ] (Formula.mk_and (gt0 x) (gt0 a))
  in
  check "a variable the pure part reads is not private: both premises kept"
    (Set.length ns = 2);

  let _, ns = run [] [ q [ x; y ]; q [ a; y ]; r [ a ] ] (gt0 x) in
  check "a variable another atom reads is not private: both premises kept"
    (Set.length ns = 3);

  let _, ns =
    run []
      [ q [ x; y ]; q [ a; T_int.zero () ] ]
      (Formula.mk_and (gt0 x) (gt0 y))
  in
  check
    "a non-instance is kept (a constant does not match a non-private variable)"
    (Set.length ns = 2);

  let _, ns =
    run [] [ q [ x; y ]; q [ a; a ] ] (Formula.mk_and (gt0 x) (gt0 y))
  in
  check "a non-linear copy is not generalised by distinct variables"
    (Set.length ns = 2);

  let _, ns = run [] [ q [ x; x ]; q [ a; a ] ] (gt0 x) in
  check "a non-linear copy is generalised by a matching non-linear atom"
    (same ns [ q [ x; x ] ]);

  let _, ns = run [] [ q [ a; b ] ] (Formula.mk_true ()) in
  check "the only atom of a predicate is never dropped" (Set.length ns = 1);

  let _, ns = run [] [ q [ a; b ]; r [ x; y ] ] (gt0 x) in
  check "an atom of another predicate is not a witness" (Set.length ns = 2);

  let ps, _ = run [ q [ x; y ]; q [ a; y ] ] [] (gt0 x) in
  check
    "a head copy with a private variable is dropped (exact under the closure)"
    (same ps [ q [ x; y ] ]);

  let ps, ns = run [ q [ x; y ] ] [ q [ a; y ] ] (gt0 x) in
  check "literals of opposite polarity are never matched"
    (Set.length ps = 1 && Set.length ns = 1);

  let ps, ns =
    run
      ~unknowns:(Set.Poly.singleton (Ident.Tvar "a"))
      []
      [ q [ x; y ]; q [ a; y ] ]
      (gt0 x)
  in
  check "an unknown is never a private variable"
    (Set.length ps = 0 && Set.length ns = 2);

  (* one shared argument spelled two ways, [-1 + x] and [-(1 - x)]: the same
     value in every model, so the copy whose second argument is the private
     [a] is dropped -- with [condense_up_to_linear] set; without it the two
     spellings do not match and both premises stay *)
  let one = T_int.one () in
  let s1 = T_int.mk_add (T_int.mk_int (Z.of_int (-1))) x in
  let s2 = T_int.mk_neg (T_int.mk_sub one x) in
  ClauseOld.condense_up_to_linear := false;
  let _, ns = run [] [ q [ s1; y ]; q [ s2; a ] ] (gt0 y) in
  check "switch off: two spellings of one integer are not identified"
    (Set.length ns = 2);
  let _, ns = run [] [ q [ s1; s2 ]; q [ a; a ] ] (gt0 x) in
  check "switch off: a private variable bound to two spellings fails"
    (Set.length ns = 2);
  ClauseOld.condense_up_to_linear := true;
  let _, ns = run [] [ q [ s1; y ]; q [ s2; a ] ] (gt0 y) in
  check "an integer argument is compared up to its linear normal form"
    (same ns [ q [ s1; y ] ]);
  let _, ns = run [] [ q [ s1; y ]; q [ T_int.mk_sub one x; a ] ] (gt0 y) in
  check "integer arguments with different values are not identified"
    (Set.length ns = 2);
  let _, ns = run [] [ q [ s1; s2 ]; q [ a; a ] ] (gt0 x) in
  check "a private variable bound twice to one value spelled two ways"
    (Set.length ns = 1);
  let _, ns = run [] [ q [ s1; x ]; q [ a; a ] ] (gt0 x) in
  check "a private variable bound twice to two different values"
    (Set.length ns = 2);

  (* the two spellings inside a constructor application whose other field
     is the private variable: the comparison descends into the pair *)
  let pdt =
    Datatype.add_cons
      (Datatype.make "pair" [ Datatype.mk_dt "pair" [] ] Datatype.FDt)
      (Datatype.mk_cons "mkpair"
         ~sels:
           [
             Datatype.mk_sel "fst" T_int.SInt; Datatype.mk_sel "snd" T_int.SInt;
           ])
  in
  let mk a b = T_dt.mk_cons pdt "mkpair" [ a; b ] in
  let qp args =
    Atom.mk_pvar_app (Ident.Pvar "P")
      (List.map args ~f:(fun _ -> T_dt.SDT pdt))
      args
  in
  let _, ns = run [] [ qp [ mk s1 y ]; qp [ mk s2 a ] ] (gt0 y) in
  check "an integer field spelled two ways inside a constructor application"
    (same ns [ qp [ mk s1 y ] ]);
  ClauseOld.condense_up_to_linear := false;
  let _, ns = run [] [ qp [ mk s1 y ]; qp [ mk s2 a ] ] (gt0 y) in
  check "switch off: the field spelled two ways keeps both premises"
    (Set.length ns = 2);
  ClauseOld.condense_up_to_linear := true;
  let _, ns = run [] [ qp [ mk s1 y ]; qp [ mk x a ] ] (gt0 y) in
  check "a field with a different value inside a constructor application"
    (Set.length ns = 2);

  (* an equation between two variables written as a linear atom is applied
     as a renaming, which lets the copy that differs only by it go *)
  let merge ps ns phi =
    ClauseOld.merge_int_var_equations ~unknowns:no_unknowns
      (set ps, set ns, phi)
  in
  let eqd = Formula.mk_atom (T_bool.mk_neq (T_int.zero ()) (T_int.mk_sub y x)) in
  let ps, ns, phi = merge [] [ q [ x; b ]; q [ y; a ] ] (Formula.or_of [ eqd; gt0 b ]) in
  let vars =
    Set.Poly.union_list
      (Formula.tvs_of phi :: List.map (Set.to_list (Set.union ps ns)) ~f:Atom.tvs_of)
  in
  check "an equation [0 != y - x] renames one variable into the other"
    (Set.length ns = 2
    && (Bool.( <> ) (Set.mem vars (Ident.Tvar "x")) (Set.mem vars (Ident.Tvar "y"))));
  let _, ns, _ =
    ClauseOld.condense ~unknowns:no_unknowns (merge [] [ q [ x; b ]; q [ y; a ] ] (Formula.or_of [ eqd; gt0 b ]))
  in
  check "after the renaming the copy over the private [a] is dropped"
    (Set.length ns = 1);
  let shifted = Formula.mk_atom (T_bool.mk_neq x (T_int.mk_add y (T_int.one ()))) in
  let _, ns, phi = merge [] [ q [ x; b ]; q [ y; a ] ] (Formula.or_of [ shifted; gt0 b ]) in
  check "an equation with an offset is not a renaming and is left alone"
    (Set.length ns = 2 && Set.mem (Formula.tvs_of phi) (Ident.Tvar "x")
     && Set.mem (Formula.tvs_of phi) (Ident.Tvar "y"));
  let _, ns, _ =
    ClauseOld.merge_int_var_equations ~unknowns:(set [ Ident.Tvar "y" ])
      (set [], set [ q [ x; b ]; q [ y; a ] ], Formula.or_of [ eqd; gt0 b ])
  in
  check "an unknown is never renamed" (Set.length ns = 2);
  let eqc = Formula.mk_atom (T_bool.mk_neq x y) in
  let _, _, phi = merge [] [ q [ x; y ] ] (Formula.mk_and eqc (gt0 b)) in
  check "an equation under a conjunction is not a premise and is left alone"
    (Set.mem (Formula.tvs_of phi) (Ident.Tvar "y"));

  body_scope_controls ();
  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
