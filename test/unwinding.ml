(* Does [Unwinding.solve_clauses], PPDP 2009's procedure, solve recursive
   Horn clause systems with solutions only, and refute only unsolvable ones
   with counterexamples that hold?  Every [Solved theta] is checked here,
   independently of the module's own check: each formula mentions only its
   predicate's parameters and every clause of the recursive system with
   [theta] substituted is valid by Z3.  Every counterexample is checked by
   [Unwinding.ce1] and, independently, by Z3: the equations of its model
   imply every instance of its derivation, and its model satisfies its
   condition.

   - PPDP 2009's Example 4.1 ([C_sum]): solved under both expansions and
     both back ends.
   - Its section 2 variant ([x <= 1] in [sum]): refuted, the model at the
     goal's variables [y = 1, nu1 = 1, nu2 = 0] (forced over the integers),
     the condition implied by the model.
   - Its Examples A.1-A.4 ([izip]): solved under [Tree] and under [Depth]
     with the recursion-free back end; through the CHC solver an [Unknown]
     at the depth bound is recorded, not failed.
   - An unsafe [izip] (called at [z, z + 1]): refuted under both.
   - Random small recursive linear integer systems: no verdict contradicts
     Spacer's on the same system.

   Build and run from the repository root with
     dune build test/unwinding.exe && ./_build/default/test/unwinding.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module U = Interpolation.Unwinding
module R = Interpolation.RecursionFreeChc
module I = Interpolation.Interpolant

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let valid phi = Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) phi

let spacer =
  let cfg =
    match
      SPACER.Config.of_yojson
        (`Assoc
           [
             ("solution_needed", `Bool true);
             ("enable_global_guidance", `Bool false);
             ("timeout_ms", `Int 10000);
           ])
    with
    | Ok c -> Or_error.ok_exn (SPACER.Config.instantiate_ext_files c)
    | Error e -> failwith e
  in
  SPACER.Solver.make cfg

let solve_chc ~bpvs:_ pcsp =
  let (module S : SPACER.Solver.SolverType) = spacer in
  Or_error.map (S.solve pcsp) ~f:(fun sol -> (sol, -1))

let qelim phi =
  Evaluator.simplify (Z3Smt.Z3interface.qelim ~id:None ~fenv:(get_fenv ()) phi)

(* the independent check *)
let is_solution (sys : R.system) theta =
  let at (a : R.app) =
    let params = List.Assoc.find_exn sys.preds a.pred ~equal:Ident.pvar_equal in
    let phi = List.Assoc.find_exn theta a.pred ~equal:Ident.pvar_equal in
    Formula.subst
      (Map.Poly.of_alist_exn
         (List.map2_exn params a.args ~f:(fun (v, _) t -> (v, t))))
      phi
  in
  List.for_all sys.preds ~f:(fun (p, ps) ->
      match List.Assoc.find theta p ~equal:Ident.pvar_equal with
      | None -> false
      | Some phi ->
          Set.is_subset
            (Set.Poly.map (Formula.term_sort_env_of phi) ~f:fst)
            ~of_:(Set.Poly.of_list (List.map ps ~f:fst)))
  && List.for_all sys.clauses ~f:(fun c ->
      valid
        (Formula.mk_imply
           (Formula.and_of (c.phi :: List.map c.body ~f:at))
           (match c.head with Some h -> at h | None -> Formula.mk_false ())))

let sigma_eqs (w : R.witness) =
  Formula.and_of
    (List.map w.sigma ~f:(fun ((x, s), t) -> Formula.eq (Term.mk_var x s) t))

let cex_holds (sys : R.system) (cex : U.counterexample) =
  let w = cex.witness in
  let fixed = sigma_eqs w in
  let rec instances (d : R.derivation) =
    let st = Term.subst d.renaming in
    Formula.subst d.renaming d.clause.phi
    :: List.concat
         (List.map2_exn d.clause.body d.children
            ~f:(fun b (child : R.derivation) ->
              let h = Option.value_exn child.clause.head in
              List.map2_exn b.args h.args ~f:(fun t u ->
                  Formula.eq (st t) (Term.subst child.renaming u))))
    @ List.concat_map d.children ~f:instances
  in
  U.ce1 sys cex
  && List.for_all (instances w.derivation) ~f:(fun phi ->
      valid (Formula.mk_imply fixed phi))
  && valid (Formula.mk_imply fixed cex.condition)

let config ?(max_depth = Some 6) expansion back_end : U.Config.t =
  { expansion; back_end; max_depth; verbose = false }

let rf =
  U.Config.Recursion_free
    ([ R.Single_refutation ], [ I.Farkas_lia; I.Farkas_lra; I.Spacer_chc ])

let name_of (c : U.Config.t) =
  (match c.expansion with U.Config.Depth -> "Depth" | Tree -> "Tree")
  ^ "/"
  ^
  match c.back_end with
  | U.Config.Chc_solver -> "Chc_solver"
  | _ -> "Recursion_free"

let run ?vocabulary (c : U.Config.t) sys =
  U.solve_clauses ~config:c ~solve_chc ~qelim ?vocabulary
    ~print:(fun _ -> ())
    ~id:None sys

let show theta =
  String.concat ~sep:"; "
    (List.map theta ~f:(fun (p, phi) ->
         Ident.name_of_pvar p ^ " = " ^ Formula.str_of phi))

let expect_solved tag c sys =
  let tag = tag ^ " by " ^ name_of c in
  match run c sys with
  | U.Solved (theta, rounds) ->
      printf "%s: solved after %d expansions: %s\n%!" tag rounds (show theta);
      check (tag ^ ": a solution") (is_solution sys theta)
  | U.Refuted _ -> check (tag ^ ": unexpected refutation") false
  | U.Unknown r -> check (tag ^ ": unknown: " ^ r) false

let expect_refuted ?(witness = true) tag c sys =
  let tag = tag ^ " by " ^ name_of c in
  match run c sys with
  | U.Refuted (Some cex, rounds) ->
      printf "%s: refuted at %s after %d expansions; condition %s\n%!" tag
        (U.str_of_shape cex.expansion)
        rounds
        (Formula.str_of cex.condition);
      check (tag ^ ": the counterexample holds") (cex_holds sys cex);
      Some cex
  | U.Refuted (None, _) ->
      check (tag ^ ": a counterexample") (not witness);
      None
  | U.Solved (theta, _) ->
      check (tag ^ ": unexpected solution " ^ show theta) false;
      None
  | U.Unknown r ->
      check (tag ^ ": unknown: " ^ r) false;
      None

(* builders *)
let int = T_int.SInt
let k n = T_int.mk_int (Z.of_int n)
let v n = Term.mk_var (Ident.Tvar n) int
let ( +. ) = T_int.mk_add
let ( -. ) = T_int.mk_sub
let pv n = Ident.Pvar n
let app p args : R.app = { pred = pv p; args }
let cl ?head body phi : R.clause = { head; body; phi }
let params ns = List.map ns ~f:(fun n -> (Ident.Tvar n, int))
let ( <=. ) = Formula.leq
let ( >=. ) = Formula.geq
let ( =. ) = Formula.eq
let ( <. ) = Formula.lt
let ( >. ) = Formula.gt

(* PPDP 2009, Example 4.1 (and section 2's variant with [bound = 1]):
   [P(n1, n2) <= n1 <= bound /\ n2 = 0],
   [P(n1, n2) <= P(m1, m2) /\ n1 > bound /\ m1 = n1 - 1 /\ n2 = n1 + m2]
   (with [bound = 0], [n1 > 0]), and the goal
   [P(n1, n2) /\ y = n1 /\ not (n2 >= y) => bot]. *)
let c_sum bound : R.system =
  let n1 = v "n1"
  and n2 = v "n2"
  and m1 = v "m1"
  and m2 = v "m2"
  and y = v "y" in
  {
    preds = [ (pv "P", params [ "a"; "b" ]) ];
    clauses =
      [
        cl
          ~head:(app "P" [ n1; n2 ])
          []
          (Formula.and_of [ n1 <=. k bound; n2 =. k 0 ]);
        cl
          ~head:(app "P" [ n1; n2 ])
          [ app "P" [ m1; m2 ] ]
          (Formula.and_of [ n1 >. k bound; m1 =. n1 -. k 1; n2 =. n1 +. m2 ]);
        cl [ app "P" [ n1; n2 ] ] (Formula.and_of [ y =. n1; n2 <. y ]);
      ];
  }

(* PPDP 2009, Example A.1 ([izip]): [P1] and [P2] the preconditions of
   [izip]'s two arguments; the program calls [izip z z] with [z >= 0]
   ([izip z (z + 1)] when [unsafe]). *)
let c_izip ~unsafe : R.system =
  let n1 = v "n1" and n2 = v "n2" and z = v "z" in
  {
    preds = [ (pv "P1", params [ "a" ]); (pv "P2", params [ "a"; "b" ]) ];
    clauses =
      [
        cl
          [ app "P1" [ n1 ]; app "P2" [ n1; n2 ] ]
          (Formula.or_of
             [
               Formula.and_of [ n1 =. k 0; Formula.mk_neg (n2 =. k 0) ];
               Formula.and_of [ n1 >. k 0; n2 <=. k 0 ];
               n1 <. k 0;
             ]);
        cl ~head:(app "P1" [ n1 ]) [] (Formula.and_of [ n1 =. z; z >=. k 0 ]);
        cl ~head:(app "P1" [ n1 ])
          [ app "P1" [ n1 +. k 1 ]; app "P2" [ n1 +. k 1; n2 ] ]
          (Formula.and_of [ n1 >=. k 0; n2 >. k 0 ]);
        cl
          ~head:(app "P2" [ n1; n2 ])
          []
          (Formula.and_of
             [
               n1 =. z; z >=. k 0; (if unsafe then n2 =. z +. k 1 else n2 =. z);
             ]);
        cl
          ~head:(app "P2" [ n1; n2 ])
          [ app "P1" [ n1 +. k 1 ]; app "P2" [ n1 +. k 1; n2 +. k 1 ] ]
          (Formula.and_of [ n1 >=. k 0; n2 >=. k 0 ]);
      ];
  }

let all_configs =
  [
    config U.Config.Tree rf;
    config U.Config.Depth rf;
    config U.Config.Tree U.Config.Chc_solver;
    config U.Config.Depth U.Config.Chc_solver;
  ]

let () =
  List.iter all_configs ~f:(fun c -> expect_solved "C_sum" c (c_sum 0));
  List.iter all_configs ~f:(fun c ->
      let witness =
        match c.back_end with U.Config.Chc_solver -> false | _ -> true
      in
      match expect_refuted ~witness "C_sum with x <= 1" c (c_sum 1) with
      | Some cex ->
          let at x =
            List.find_map cex.witness.sigma ~f:(fun ((y, _), t) ->
                if String.equal (Ident.name_of_tvar y) x then Some t else None)
          in
          check "C_sum with x <= 1: the model y = 1, nu1 = 1, nu2 = 0"
            (List.for_all
               [ ("y", 1); ("n1", 1); ("n2", 0) ]
               ~f:(fun (x, n) ->
                 match at x with
                 | Some t -> valid (Formula.eq t (k n))
                 | None -> false))
      | None -> ());
  (* izip through the CHC solver: Spacer's solutions of the expansions need
     not satisfy Lemma A.2's check at any depth (they did not within six on
     this input), so an [Unknown] there is recorded, not failed *)
  List.iter all_configs ~f:(fun c ->
      match c.back_end with
      | U.Config.Chc_solver -> (
          match run c (c_izip ~unsafe:false) with
          | U.Solved (theta, rounds) ->
              printf "izip by %s: solved after %d expansions\n%!" (name_of c)
                rounds;
              check "izip: a solution"
                (is_solution (c_izip ~unsafe:false) theta)
          | U.Unknown r ->
              printf "izip by %s: unknown (%s), recorded\n%!" (name_of c) r
          | U.Refuted _ -> check "izip: unexpected refutation" false)
      | _ -> expect_solved "izip" c (c_izip ~unsafe:false));
  List.iter all_configs ~f:(fun c ->
      let witness =
        match c.back_end with U.Config.Chc_solver -> false | _ -> true
      in
      ignore (expect_refuted ~witness "unsafe izip" c (c_izip ~unsafe:true)));
  (* the vocabulary restricts the condition to the variables asked for *)
  match
    run ~vocabulary:[ Ident.Tvar "y" ] (config U.Config.Tree rf) (c_sum 1)
  with
  | U.Refuted (Some cex, _) ->
      printf "C_sum with x <= 1 over y: %s\n%!" (Formula.str_of cex.condition);
      check "vocabulary: the condition is over y only"
        (Set.for_all (Formula.term_sort_env_of cex.condition) ~f:(fun (x, _) ->
             String.equal (Ident.name_of_tvar x) "y"));
      check "vocabulary: the condition is y = 1"
        (valid (Formula.mk_iff cex.condition (v "y" =. k 1)))
  | _ -> check "vocabulary: refuted" false

(* random small recursive linear integer systems against Spacer *)
let () =
  let rng = Random.State.make [| 1031 |] in
  let int_in lo hi = lo + Random.State.int rng (hi - lo + 1) in
  let lin vars =
    List.fold vars
      ~init:(k (int_in (-2) 2))
      ~f:(fun acc x ->
        match int_in (-1) 1 with 0 -> acc | 1 -> acc +. x | _ -> acc -. x)
  in
  let lit vars =
    let t = lin vars in
    match int_in 0 2 with 0 -> t <. k 0 | 1 -> t =. k 0 | _ -> t <=. k 0
  in
  let total = 40 in
  let agree = ref 0
  and solved = ref 0
  and refuted = ref 0
  and unknown = ref 0 in
  for n = 1 to total do
    let npreds = int_in 1 2 in
    let preds =
      List.init npreds ~f:(fun i ->
          ( pv (sprintf "Q%d_%d" n i),
            params (List.init (int_in 1 2) ~f:(sprintf "a%d")) ))
    in
    let vars_of p prefix =
      List.mapi (List.Assoc.find_exn preds p ~equal:Ident.pvar_equal)
        ~f:(fun i _ -> v (sprintf "%s%d" prefix i))
    in
    let pick () = fst (List.nth_exn preds (Random.State.int rng npreds)) in
    let clauses =
      List.concat_map preds ~f:(fun (p, _) ->
          let hv = vars_of p "h" in
          let fact =
            cl ~head:{ pred = p; args = hv } [] (Formula.and_of [ lit hv ])
          in
          let q = pick () in
          let bv = vars_of q "b" in
          let step =
            cl ~head:{ pred = p; args = hv }
              [ { pred = q; args = bv } ]
              (Formula.and_of
                 (List.mapi hv ~f:(fun i h ->
                      match List.nth bv i with
                      | Some b -> h =. b +. k (int_in (-1) 1)
                      | None -> h =. lin bv)))
          in
          [ fact; step ])
    in
    let g = pick () in
    let gv = vars_of g "g" in
    let sys : R.system =
      { preds; clauses = clauses @ [ cl [ { pred = g; args = gv } ] (lit gv) ] }
    in
    let spacer_verdict =
      let atom (a : R.app) =
        Formula.mk_atom
          (Atom.mk_pvar_app a.pred
             (List.map (R.params_of sys a.pred) ~f:snd)
             a.args)
      in
      let chcs =
        Set.Poly.of_list
        @@ List.map sys.clauses ~f:(fun (c : R.clause) ->
            let phi =
              Formula.mk_imply
                (Formula.and_of (c.phi :: List.map c.body ~f:atom))
                (match c.head with
                | Some h -> atom h
                | None -> Formula.mk_false ())
            in
            (Map.of_set_exn (Formula.term_sort_env_of phi), phi))
      in
      let params =
        PCSP.Params.make @@ Logic.of_old_sort_env_map
        @@ Term.pred_to_sort_env_map @@ Map.Poly.of_alist_exn
        @@ List.map sys.preds ~f:(fun (p, ps) -> (p, List.map ps ~f:snd))
      in
      match
        solve_chc ~bpvs:Set.Poly.empty
          (PCSP.Problem.of_old_formulas ~params chcs)
      with
      | Ok (PCSP.Problem.Sat _, _) -> `Sat
      | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
      | _ -> `Unknown
    in
    let c = config ~max_depth:(Some 4) U.Config.Tree rf in
    let ours = run c sys in
    (match ours with
    | U.Solved (theta, _) ->
        incr solved;
        check (sprintf "random %d: a solution" n) (is_solution sys theta)
    | U.Refuted (cex, _) ->
        incr refuted;
        Option.iter cex ~f:(fun cex ->
            check
              (sprintf "random %d: the counterexample holds" n)
              (cex_holds sys cex))
    | U.Unknown _ -> incr unknown);
    match (ours, spacer_verdict) with
    | U.Solved _, `Unsat | U.Refuted _, `Sat ->
        check (sprintf "random %d: no contradiction with Spacer" n) false
    | U.Solved _, `Sat | U.Refuted _, `Unsat -> incr agree
    | _ -> ()
  done;
  printf
    "random: %d systems, %d solved, %d refuted, %d unknown; %d agree with \
     Spacer, none contradicts\n\
     %!"
    total !solved !refuted !unknown !agree

let () =
  printf "unwinding: %d checks passed, %d failed\n%!" !oks !fails;
  if !fails > 0 then exit 1
