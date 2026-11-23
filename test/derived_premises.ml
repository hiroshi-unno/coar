(* Does [ClauseOld.drop_derived_premises] drop exactly the premises a definite clause of the set
 * derives, and is the clause set it returns equivalent to its input?
 *
 * The pass removes a premise [p(t)] from a clause [C] when some definite clause
 * [D = p(t') <- N_D, not Phi_D] of the set has an instance [D sigma] whose head is [p(t)], whose
 * premises are premises of [C] other than [p(t)], and whose pure disjuncts are disjuncts of
 * [C]'s pure part (up to the names of bound variables, the per-disjunct normal form, and terms
 * [C]'s pure part equates).  Given [D], [C] and [C] without [p(t)] then hold in the same
 * interpretations, so the set keeps its solutions.  Cases:
 *   - a return site's premise derived by its call site (same context, same argument) is dropped;
 *   - it is kept when the call site has a pure constraint the return site lacks, and dropping it
 *     there is shown NOT equivalent (the test can tell a wrong drop);
 *   - it is kept when the definite clause would need the premise itself;
 *   - a head atom is never dropped;
 *   - a premise whose argument is a variable the pure part equates with the derived term is
 *     dropped;
 *   - a closed quantified constraint written with other bound names is still matched;
 *   - the [is_old] argument: a pair of two old clauses is not tested again;
 *   - the [droppable] argument: a premise of a predicate the caller may redefine (a strategy
 *     placeholder defined by a fact it discards afterwards) is kept, and the drop the fact
 *     licenses is shown not equivalent once the fact is discarded.
 * Every result is checked equivalent to its input by Z3 as a set: for every interpretation of
 * the predicates (each read as an array of Booleans), the universal closures of the input set
 * and of the output set are both true or both false.  A randomised part plants instances of
 * random definite clauses' bodies into random clauses and checks that the planted premise is
 * dropped and the set stays equivalent, and checks equivalence on perturbed plantings.
 *
 * Build and run with
 *   dune build test/derived_premises.exe && ./_build/default/test/derived_premises.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let int_s = T_int.SInt
let v name = Term.mk_var (Ident.Tvar name) int_s
let num n = T_int.mk_int (Z.of_int n)

let app p args =
  Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:(fun _ -> int_s)) args

let set = Set.Poly.of_list

let encode_atom = function
  | Atom.App (Predicate.Var (Ident.Pvar p, sargs), args, _) ->
      let sort =
        List.fold_right sargs ~init:T_bool.SBool ~f:(fun s acc ->
            T_array.mk_array_sort s acc)
      in
      let arr = Term.mk_var (Ident.Tvar ("arr_" ^ p)) sort in
      Formula.eq (T_array.mk_select_app arr args) (T_bool.mk_true ())
  | a -> Formula.mk_atom a

let closure (_, ps, ns, phi) =
  let body =
    Formula.or_of
      (List.map (Set.to_list ps) ~f:encode_atom
      @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (encode_atom a))
      @ [ phi ])
  in
  let fv =
    Set.to_list (Formula.term_sort_env_of body)
    |> List.filter ~f:(fun (x, _) ->
           not (String.is_prefix (Ident.name_of_tvar x) ~prefix:"arr_"))
  in
  Formula.forall fv body

let closure_set cls = Formula.and_of (List.map (Set.to_list cls) ~f:closure)

let equivalent cls cls' =
  let query =
    Formula.mk_neg (Formula.mk_iff (closure_set cls) (closure_set cls'))
  in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty
      [ query ]
  with
  | `Unsat -> `Eq
  | `Sat _ -> `Neq
  | _ -> `Unknown

(* a clause [(senv, ps, ns, phi)] over integer variables *)
let clause ps ns lits =
  let phi = Formula.or_of lits in
  let atoms = Set.union (set ps) (set ns) in
  let vars =
    Set.union (Formula.term_sort_env_of phi)
      (Set.concat_map atoms ~f:(fun a -> Formula.term_sort_env_of (Formula.mk_atom a)))
  in
  let senv =
    Map.Poly.of_alist_reduce
      (List.map (Set.to_list vars) ~f:(fun (x, s) -> (x, Logic.ExtTerm.of_old_sort s)))
      ~f:(fun a _ -> a)
  in
  ((senv, set ps, set ns, phi) : ClauseOld.t)

let unknowns = Set.Poly.empty

let run cls = ClauseOld.drop_derived_premises ~unknowns (set cls)

let premises cls =
  Set.fold cls ~init:0 ~f:(fun acc (_, _, ns, _) -> acc + Set.length ns)

let eq_check name cls cls' =
  match equivalent (set cls) cls' with
  | `Eq -> check (name ^ ": equivalent") true
  | `Neq -> check (name ^ ": equivalent") false
  | `Unknown ->
      incr undecided;
      printf "undecided %s\n%!" name

let neq_check name cls cls' =
  match equivalent (set cls) (set cls') with
  | `Neq -> check (name ^ ": the drop would not be equivalent") true
  | `Eq -> check (name ^ ": the drop would not be equivalent") false
  | `Unknown ->
      incr undecided;
      printf "undecided %s\n%!" name

let x = v "x" and y = v "y" and z = v "z" and w = v "w" and u = v "u"

(* a call site: [p(x) <- q(x, y), y > 0]; its pure part is [y <= 0] *)
let call = clause [ app "p" [ x ] ] [ app "q" [ x; y ] ] [ Formula.leq y (num 0) ]

let hand () =
  (* the return site has the call site's context and the derived premise *)
  let ret =
    clause [ app "r" [ z ] ] [ app "q" [ z; w ]; app "p" [ z ]; app "s" [ z ] ]
      [ Formula.leq w (num 0); Formula.geq z (num 7) ]
  in
  let out = run [ call; ret ] in
  check "return site loses its derived premise" (premises out = 3);
  eq_check "return site" [ call; ret ] out;
  (* the return site lacks the call site's constraint [y > 0] *)
  let ret' =
    clause [ app "r" [ z ] ] [ app "q" [ z; w ]; app "p" [ z ] ] [ Formula.geq z (num 7) ]
  in
  let out = run [ call; ret' ] in
  check "missing constraint keeps the premise" (premises out = 3);
  let dropped' = clause [ app "r" [ z ] ] [ app "q" [ z; w ] ] [ Formula.geq z (num 7) ] in
  neq_check "missing constraint" [ call; ret' ] [ call; dropped' ];
  (* the definite clause needs the premise itself *)
  let self_def = clause [ app "p" [ x ] ] [ app "p" [ x ] ] [] in
  let ret'' = clause [ app "r" [ z ] ] [ app "p" [ z ] ] [] in
  let out = run [ self_def; ret'' ] in
  check "a definition needing the premise keeps it" (premises out = 2);
  (* a head atom is not touched *)
  let head = clause [ app "p" [ z ] ] [ app "q" [ z; w ] ] [ Formula.leq w (num 0) ] in
  let out = run [ call; head ] in
  check "a head atom is not dropped"
    (Set.exists out ~f:(fun (_, ps, _, _) -> Set.length ps = 1 && Set.mem ps (app "p" [ z ])));
  (* the premise's argument is a variable equated with the derived one *)
  let ret_eq =
    clause [ app "r" [ z ] ] [ app "q" [ z; w ]; app "p" [ u ] ]
      [ Formula.leq w (num 0); Formula.neq u z ]
  in
  let out = run [ call; ret_eq ] in
  check "an equated argument is matched" (premises out = 2);
  eq_check "equated argument" [ call; ret_eq ] out;
  (* a quantified constraint written with other bound names *)
  let k = Ident.Tvar "k" and k' = Ident.Tvar "k2" in
  let qf kv y = Formula.exists [ (kv, int_s) ] (Formula.gt (Term.mk_var kv int_s) y) in
  let call_q = clause [ app "p" [ x ] ] [ app "q" [ x; y ] ] [ qf k y ] in
  let ret_q =
    clause [ app "r" [ z ] ] [ app "q" [ z; w ]; app "p" [ z ] ] [ qf k' w ]
  in
  let out = run [ call_q; ret_q ] in
  check "an alpha-variant of a quantified disjunct is matched" (premises out = 2);
  eq_check "alpha-variant" [ call_q; ret_q ] out;
  (* old pairs are not tested again *)
  let out =
    ClauseOld.drop_derived_premises ~unknowns ~is_old:(fun _ -> true) (set [ call; ret ])
  in
  check "two old clauses are not tested again" (premises out = 4);
  (* a protected placeholder: a game solver's strategy refinement hands in a
     fact [f(x)] for a strategy predicate it will discard and synthesise anew,
     beside a clause reading [f(z)].  The fact licenses dropping [f(z)], and
     the drop is an equivalence of the set with the fact; without the fact it
     is not, so a predicate the caller may redefine must not be dropped *)
  let fact = clause [ app "f" [ x ] ] [] [] in
  let reader =
    clause [ app "r" [ z ] ] [ app "f" [ z ]; app "s" [ z ] ] [ Formula.leq z (num 0) ]
  in
  let out = run [ fact; reader ] in
  check "a fact licenses the drop when every predicate is droppable" (premises out = 1);
  eq_check "fact-licensed drop, fact kept" [ fact; reader ] out;
  let out' = Set.filter out ~f:(fun (_, ps, _, _) -> not (Set.mem ps (app "f" [ x ]))) in
  neq_check "fact-licensed drop, fact discarded afterwards" [ reader ]
    (Set.to_list out');
  let out =
    ClauseOld.drop_derived_premises ~unknowns ~droppable:(fun p -> String.(p <> "f"))
      (set [ fact; reader ])
  in
  check "a protected predicate's premise is kept" (premises out = 2);
  (* the counter-play shape of the regression: placeholders [f], [g] with facts,
     an ordinary [u] read under both, protected predicates left alone while
     the ordinary call/return drop still fires *)
  let g_fact = clause [ app "g" [ y ] ] [] [] in
  let use =
    clause [ app "u" [ z ] ] [ app "f" [ z ]; app "g" [ w ]; app "q" [ z; w ]; app "p" [ z ] ]
      [ Formula.leq w (num 0) ]
  in
  let out =
    ClauseOld.drop_derived_premises ~unknowns
      ~droppable:(fun p -> not (List.mem [ "f"; "g" ] p ~equal:String.equal))
      (set [ fact; g_fact; call; use ])
  in
  let use_ns =
    Set.find_map out ~f:(fun (_, ps, ns, _) ->
        if Set.mem ps (app "u" [ z ]) then Some ns else None)
  in
  check "placeholders kept, ordinary derived premise dropped"
    (match use_ns with
    | Some ns ->
        Set.mem ns (app "f" [ z ]) && Set.mem ns (app "g" [ w ])
        && not (Set.mem ns (app "p" [ z ]))
    | None -> false);
  eq_check "placeholders kept" [ fact; g_fact; call; use ] out

let random () =
  let rng = Random.State.make [| 2026; 10; 22 |] in
  let vars = [| "a"; "b"; "c"; "d" |] in
  let tv () = v vars.(Random.State.int rng (Array.length vars)) in
  let lit () =
    let t = tv () and c = num (Random.State.int rng 5 - 2) in
    match Random.State.int rng 3 with
    | 0 -> Formula.leq t c
    | 1 -> Formula.geq t c
    | _ -> Formula.neq t (tv ())
  in
  let planted = ref 0 and planted_dropped = ref 0 in
  for n = 1 to 60 do
    (* the definite clause over a..d *)
    let body =
      List.init (1 + Random.State.int rng 2) ~f:(fun i ->
          app (sprintf "q%d" i) [ tv (); tv () ])
    in
    let lits = List.init (Random.State.int rng 3) ~f:(fun _ -> lit ()) in
    let head_args = [ tv () ] in
    let d = clause [ app "p" head_args ] body lits in
    (* a renaming of a..d into fresh names, some merged *)
    let target = [| "m"; "n"; "o"; "m" |] in
    let sigma =
      Map.Poly.of_alist_exn
        (Array.to_list
           (Array.mapi vars ~f:(fun i nm ->
                (Ident.Tvar nm, v target.((i + n) mod 4)))))
    in
    let inst_a = Atom.subst sigma and inst_f = Formula.subst sigma in
    let perturb = n mod 3 = 0 in
    let extra = if Random.State.bool rng then [ Formula.geq (v "m") (num 3) ] else [] in
    let c_lits =
      (if perturb then List.drop (List.map lits ~f:inst_f) 1 else List.map lits ~f:inst_f)
      @ extra
    in
    let c =
      clause [ app "r" [ v "m" ] ]
        ((app "p" (List.map head_args ~f:(Term.subst sigma)))
        :: List.map body ~f:inst_a)
        c_lits
    in
    let out = run [ d; c ] in
    let name = sprintf "random %d%s" n (if perturb then " (perturbed)" else "") in
    (* complete only where every variable of the definite clause's pure part
       also occurs in an atom: a variable of the pure part alone is bound by
       matching a disjunct, and the normal form of a comparison follows the
       names of its variables, so such a match can be missed *)
    let atom_vars =
      Set.concat_map (set (app "p" head_args :: body)) ~f:(fun a ->
          Formula.tvs_of (Formula.mk_atom a))
    in
    let pure_only =
      List.exists lits ~f:(fun l -> not (Set.is_subset (Formula.tvs_of l) ~of_:atom_vars))
    in
    if ((not perturb) || List.is_empty lits) && not pure_only then (
      incr planted;
      if premises out < premises (set [ d; c ]) then incr planted_dropped
      else
        printf "kept %s: D = %s | C = %s\n" name
          (Formula.str_of (closure d)) (Formula.str_of (closure c)));
    eq_check name [ d; c ] out
  done;
  printf "planted %d, dropped %d\n" !planted !planted_dropped;
  check "every planted derived premise is dropped" (!planted = !planted_dropped)

let scope_controls () =
  let x = Ident.Tvar "derived_scope_x" and y = Ident.Tvar "derived_scope_y" in
  let xi = Term.mk_var x int_s and yi = Term.mk_var y int_s in
  let fx = Term.mk_fvar_app x [int_s] int_s [num 0] in
  let fy = Term.mk_fvar_app y [int_s] int_s [num 0] in
  let atom t = app "derived_scope_P" [t] in
  let uni v = Map.Poly.singleton v (Logic.ExtTerm.of_old_sort int_s) in
  let d = uni x, set [atom xi], Set.Poly.empty, Formula.neq fx xi in
  let c = uni y, Set.Poly.empty, set [atom yi], Formula.neq fy yi in
  let input = set [d;c] in
  let output = ClauseOld.drop_derived_premises ~unknowns:Set.Poly.empty input in
  check "scalar instance keeps independent function heads" (Set.equal input output);
  (* Pin the independent functions before binding the scalar variables, so
     the oracle never receives same-spelled scalar and function binders. *)
  let pinned_clause (uni,ps,ns,phi) =
    let pin = function
      | Term.FunApp (FVar (f,_,_),_,_) when Ident.tvar_equal f x -> num 0
      | Term.FunApp (FVar (f,_,_),_,_) when Ident.tvar_equal f y -> num 1
      | t -> t
    in
    let interpret a =
      let _,_,ts,_ = Atom.let_pvar_app a in
      Formula.eq (List.hd_exn ts) (num 0)
    in
    let body = Formula.or_of
      (Formula.map_term_no_binders ~f:pin phi
       :: List.map (Set.to_list ps) ~f:interpret
       @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (interpret a))) in
    Formula.mk_forall (List.map (Map.Poly.to_alist uni)
      ~f:(fun (v,s) -> v,Logic.ExtTerm.to_old_sort s)) body
  in
  let valid phi =
    match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
      [Formula.mk_neg phi] with `Unsat -> true | _ -> false
  in
  check "pinned unequal functions have a model of both original clauses"
    (valid (Formula.and_of [pinned_clause d;pinned_clause c]));
  let u,ps,_,phi = c in
  let wrong = u,ps,Set.Poly.empty,phi in
  check "dropping the premise breaks that pinned model"
    (match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
      [Formula.mk_neg (pinned_clause wrong)] with
     | `Sat _ -> true | _ -> false);
  let simple_d = uni x,set [atom xi],Set.Poly.empty,Formula.neq (num 0) xi in
  let simple_c = uni y,Set.Poly.empty,set [atom yi],Formula.neq (num 0) yi in
  let reduced = ClauseOld.drop_derived_premises ~unknowns:Set.Poly.empty
    (set [simple_d;simple_c]) in
  check "ordinary scalar instance remains droppable" (premises reduced = 0);
  let b = Ident.Tvar "derived_scope_bool" in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar b) [] []) in
  let scalar = Term.mk_var b T_bool.SBool in
  let neg = Term.mk_fsym_app (T_bool.Formula (Formula.mk_neg alias)) [] in
  let pa t = Atom.mk_pvar_app (Ident.Pvar "derived_scope_bool_P") [T_bool.SBool] [t] in
  let uni = Map.Poly.singleton b (Logic.ExtTerm.of_old_sort T_bool.SBool) in
  let d = uni,set [pa scalar],Set.Poly.empty,alias in
  let c = uni,Set.Poly.empty,set [pa neg],alias in
  let input = set [d;c] in
  check "private Boolean alias is not a closed defining-clause literal"
    (Set.equal input (ClauseOld.drop_derived_premises ~unknowns:Set.Poly.empty input));
  (* Independently choose P(z) = not z. Both original clauses become a
     tautology; removing C's premise instead demands every Boolean be true. *)
  let bool = Formula.of_bool_term scalar in
  let original = Formula.mk_forall [b,T_bool.SBool]
    (Formula.mk_or (Formula.mk_neg bool) bool) in
  check "Boolean originals admit P(z) = not z" (valid (Formula.mk_and original original));
  check "Boolean false drop breaks that chosen interpretation"
    (match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
      [Formula.mk_neg (Formula.mk_forall [b,T_bool.SBool] bool)] with
     | `Sat _ -> true | _ -> false)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    scope_controls ();
    printf "derived premises scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1))

(* The pass keeps the normalised disjuncts of a pure part in a per-domain
   cache keyed by the pure part's address, and normalising a disjunct that
   compares two array lambdas draws fresh names.  Whether a lookup hits
   depends on whether the collector moved the key since it was stored, so a
   cached computation that drew names would make the fresh-name counter after
   the pass, and every name drawn later, depend on the collector's timing.
   Here the input is promoted first, so it does not move and a second call
   hits whatever the cache holds: the counter must advance by the same amount
   on the first call (a miss), the second (a hit if the drawing computation was
   kept) and a third after a compaction (which may or may not move it).  With
   the drawing computation cached, the counts were 4, 0, 0. *)
let gc_independent_draws () =
  let x = Ident.Tvar "derived_gc_x" and y = Ident.Tvar "derived_gc_y" in
  let xi = Term.mk_var x int_s and yi = Term.mk_var y int_s in
  let lam name k =
    let b = Ident.Tvar name in
    T_array.mk_lambda (b, int_s) int_s
      (T_int.mk_add (Term.mk_var b int_s) (num k))
  in
  let lambdas = Formula.neq (lam "derived_gc_a" 0) (lam "derived_gc_b" 1) in
  let atom t = app "derived_gc_P" [ t ] in
  let uni v = Map.Poly.singleton v (Logic.ExtTerm.of_old_sort int_s) in
  let d =
    ( uni x,
      set [ atom xi ],
      Set.Poly.empty,
      Formula.or_of [ Formula.neq (num 0) xi; lambdas ] )
  in
  let c =
    ( uni y,
      Set.Poly.empty,
      set [ atom yi ],
      Formula.or_of [ Formula.neq (num 0) yi; lambdas ] )
  in
  let input = set [ d; c ] in
  Gc.full_major ();
  let advance () =
    let s0 = Ident.fresh_stamp () in
    let out = ClauseOld.drop_derived_premises ~unknowns:Set.Poly.empty input in
    (Ident.fresh_stamp () - s0, out)
  in
  let a1, o1 = advance () in
  let a2, o2 = advance () in
  Gc.compact ();
  let a3, o3 = advance () in
  printf "draws per call: %d, %d, %d\n" a1 a2 a3;
  check "the pass draws fresh names on this input (the check is not vacuous)"
    (a1 > 0);
  check
    "a call that may hit the address-keyed cache draws as many names as one \
     that misses"
    (a1 = a2 && a1 = a3);
  check "the three calls return the same set"
    (Set.equal o1 o2 && Set.equal o1 o3)

let () =
  gc_independent_draws ();
  scope_controls ();
  hand ();
  random ();
  printf "%d ok, %d failed, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
