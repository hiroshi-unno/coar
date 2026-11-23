(* Does the qualifier generator's per-atom normalisation built disjunct by
 * disjunct ([normalize_per_atom.copies = By_disjunct]) give the disjuncts the
 * whole-formula one gives, up to the names of bound variables?
 *
 * Part 1, random: pure parts made of disjuncts with and without binders (a
 * universal, an existential, a let), classes of equal variables, and atoms
 * over different variables.  For each, [per_atom_disjuncts_whole] and
 * [per_atom_disjuncts_by_disjunct] are run from the same fresh-name counter;
 * the two results' sets of alpha-canonical keys must be equal, and the
 * disjunctions are asked of Z3 to be equivalent.  The fresh-name draws of the
 * two are reported.  A mutant ([~restrict:false], an image keyed on the
 * disjunct alone) must be told apart on some input.
 *
 * Part 2, with FILE ... arguments: SMT-LIB inputs read and put in clausal
 * form, the generator built with the switch off and on from counters at 0;
 * every normalised clause of one side must have a partner on the other with
 * the same atoms and the same alpha-canonical disjuncts, or else one Z3
 * proves equivalent.  The time of each normalisation is printed.  Run from
 * the repository root.
 *
 *   dune build test/normalize_per_atom.exe && \
 *     ./_build/default/test/normalize_per_atom.exe [FILE ...] *)

open Core
open Ast
open Ast.LogicOld

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

(* let binders renamed in pre-order; [Formula.aconv_tvar_norm] renames them
   again together with the quantifier binders, so this pass is no longer
   needed for the key and is kept as it was *)
let rec canon_lets_fml next = function
  | Formula.Atom (a, _) -> Formula.mk_atom (canon_lets_atm next a)
  | Formula.UnaryOp (o, p, _) -> Formula.mk_unop o (canon_lets_fml next p)
  | Formula.BinaryOp (o, p, q, _) ->
      let p = canon_lets_fml next p in
      Formula.mk_binop o p (canon_lets_fml next q)
  | Formula.Bind (b, s, p, _) -> Formula.mk_bind b s (canon_lets_fml next p)
  | Formula.LetFormula (v, s, d, b, _) ->
      let d = canon_lets_trm next d in
      let v' = next () in
      Formula.mk_let_formula v' s d
        (canon_lets_fml next (Formula.rename (Map.Poly.singleton v v') b))
  | phi -> phi

and canon_lets_atm next = function
  | Atom.App (p, ts, _) -> Atom.mk_app p (List.map ts ~f:(canon_lets_trm next))
  | a -> a

and canon_lets_trm next = function
  | Term.FunApp (T_bool.Formula phi, ts, _) ->
      let phi = canon_lets_fml next phi in
      Term.mk_fsym_app (T_bool.Formula phi) (List.map ts ~f:(canon_lets_trm next))
  | Term.FunApp (s, ts, _) ->
      Term.mk_fsym_app s (List.map ts ~f:(canon_lets_trm next))
  | Term.LetTerm (v, s, d, b, _) ->
      let d = canon_lets_trm next d in
      let v' = next () in
      Term.mk_let_term v' s d
        (canon_lets_trm next (Term.rename (Map.Poly.singleton v v') b))
  | t -> t

let canonical_key phi =
  let lcnt = ref 0 in
  let phi =
    canon_lets_fml
      (fun () ->
        Int.incr lcnt;
        Ident.Tvar (sprintf "#l%d" !lcnt))
      phi
  in
  let cnt = ref 0 in
  Formula.str_of
  @@ Formula.aconv_tvar_norm
       (fun () ->
         Int.incr cnt;
         Ident.Tvar (sprintf "#d%d" !cnt))
       phi

let keys set = Set.Poly.map set ~f:canonical_key

let equivalent ?(fenv = Map.Poly.empty) phi phi' =
  let query = Formula.mk_neg (Formula.mk_iff phi phi') in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~id:None fenv [ query ]
  with
  | `Unsat -> true
  | _ -> false

(* Part 1 *)

let nvars = 6
let xv i = Ident.Tvar (sprintf "x%d" i)
let xt i = Term.mk_var (xv i) T_int.SInt

let rand_leaf () =
  let i = Random.int nvars and j = Random.int nvars in
  let c = T_int.mk_int (Z.of_int (Random.int 7 - 3)) in
  match Random.int 6 with
  | 0 -> Formula.leq (xt i) (xt j)
  | 1 -> Formula.lt (xt i) c
  | 2 ->
      let z = Ident.Tvar "z" in
      let zt = Term.mk_var z T_int.SInt in
      Formula.forall [ (z, T_int.SInt) ]
        (Formula.or_of [ Formula.lt zt (xt i); Formula.geq zt (xt j) ])
  | 3 ->
      let z = Ident.Tvar "z" in
      let zt = Term.mk_var z T_int.SInt in
      Formula.exists [ (z, T_int.SInt) ]
        (Formula.and_of
           [ Formula.eq zt (T_int.mk_add (xt i) (xt j)); Formula.gt zt c ])
  | 4 ->
      let w = Ident.Tvar "w" in
      Formula.mk_let_formula w T_int.SInt
        (T_int.mk_add (xt i) c)
        (Formula.leq (Term.mk_var w T_int.SInt) (xt j))
  | _ -> Formula.neq (xt i) (xt j)

let random_case () =
  let uni_senv =
    Map.Poly.of_alist_exn
    @@ List.init nvars ~f:(fun i -> (xv i, Logic.IntTerm.SInt))
  in
  let exi_senv =
    Map.Poly.singleton (Ident.Tvar "P")
      (Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.IntTerm.SInt; Logic.BoolTerm.SBool ])
  in
  let leaves =
    List.init
      (2 + Random.int 7)
      ~f:(fun _ -> Logic.ExtTerm.of_old_formula (rand_leaf ()))
  in
  let phi = Logic.BoolTerm.or_of leaves in
  (* disjoint classes of two or three variables *)
  let perm = List.permute (List.init nvars ~f:Fn.id) in
  let rec classes = function
    | a :: b :: c :: rest when Random.bool () ->
        Set.Poly.of_list [ xv a; xv b; xv c ] :: classes rest
    | a :: b :: rest when Random.int 3 > 0 ->
        Set.Poly.of_list [ xv a; xv b ] :: classes rest
    | _ :: rest -> classes rest
    | [] -> []
  in
  let eqcs =
    Set.Poly.of_list
    @@ List.map (classes perm) ~f:(fun c -> (c, Logic.IntTerm.SInt))
  in
  let atms =
    Set.Poly.of_list
    @@ List.init
         (2 + Random.int 3)
         ~f:(fun _ ->
           Logic.Term.mk_apps
             (Logic.Term.mk_var (Ident.Tvar "P"))
             [
               Logic.Term.mk_var (xv (Random.int nvars));
               Logic.Term.mk_var (xv (Random.int nvars));
             ])
  in
  (exi_senv, uni_senv, atms, Logic.Term.fvs_of phi, phi, eqcs)

let draws () = Atomic.get Ident.tvar_count

let part1 n =
  let mutant_apart = ref 0 and draws_old = ref 0 and draws_new = ref 0 in
  let elems_old = ref 0 and elems_new = ref 0 and elems_rel = ref 0 in
  for k = 1 to n do
    let exi_senv, uni_senv, atms, fvs_phi, phi, eqcs = random_case () in
    let d0 = draws () in
    let old =
      Qualifier.Generator.per_atom_disjuncts_whole exi_senv uni_senv atms
        fvs_phi phi eqcs
    in
    let d1 = draws () in
    let nw =
      Qualifier.Generator.per_atom_disjuncts_by_disjunct exi_senv uni_senv
        atms fvs_phi phi eqcs
    in
    let d2 = draws () in
    let kn_of_nw = keys nw in
    let mut =
      Qualifier.Generator.per_atom_disjuncts_by_disjunct ~restrict:false
        exi_senv uni_senv atms fvs_phi phi eqcs
    in
    let rel =
      Qualifier.Generator.per_atom_disjuncts_by_disjunct ~relevant_only:true
        exi_senv uni_senv atms fvs_phi phi eqcs
    in
    check (sprintf "random %d: relevant-only is a subset" k)
      (Set.is_subset (keys rel) ~of_:kn_of_nw);
    if k <= 200 then (
      (* the clause the images are put in: the pure part and the
         disequalities of every class *)
      let ctx =
        Logic.ExtTerm.to_old_fml exi_senv uni_senv phi
        :: List.concat_map (Set.to_list eqcs) ~f:(fun (eqc, ty) ->
            match Set.to_list eqc with
            | [] -> []
            | v :: vs ->
                let s = Logic.ExtTerm.to_old_sort ty in
                List.map vs ~f:(fun v' ->
                    Formula.neq (Term.mk_var v s) (Term.mk_var v' s)))
      in
      check
        (sprintf "random %d: relevant-only clause equivalent (Z3)" k)
        (equivalent
           (Formula.or_of (ctx @ Set.to_list nw))
           (Formula.or_of (ctx @ Set.to_list rel))));
    elems_rel := !elems_rel + Set.length rel;
    draws_old := !draws_old + (d1 - d0);
    draws_new := !draws_new + (d2 - d1);
    elems_old := !elems_old + Set.length old;
    elems_new := !elems_new + Set.length nw;
    let ko = keys old and kn = keys nw in
    check (sprintf "random %d: same disjuncts up to bound names" k)
      (Set.equal ko kn);
    if k <= 200 then
      check
        (sprintf "random %d: equivalent (Z3)" k)
        (equivalent
           (Formula.or_of (Set.to_list old))
           (Formula.or_of (Set.to_list nw)));
    if not (Set.equal ko (keys mut)) then incr mutant_apart
  done;
  printf
    "random: %d cases, elements whole %d by-disjunct %d, draws whole %d \
     by-disjunct %d, mutant told apart on %d, elements relevant-only %d\n\
     %!"
    n !elems_old !elems_new !draws_old !draws_new !mutant_apart !elems_rel;
  check "random: the mutant is told apart somewhere" (!mutant_apart > 0)

(* Part 2 *)

let base_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell_seq3.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let normalized ~by_disjunct pcsp =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.normalize_pcsp = true;
            normalize_per_atom =
              {
                base_cfg.normalize_per_atom with
                copies =
                  (if by_disjunct then By_disjunct { relevant_only = false }
                   else Whole);
              };
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  G.normalized_problem

let counters =
  Ident.
    [
      tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
      rvar_count; pvar_count; parameter_cout; head_arg_count;
    ]

let reset_counters () = List.iter counters ~f:(fun c -> Atomic.set c 0)

let compare_file file =
  let read () =
    PCSP.Problem.to_cnf
      (PCSP.Problem.to_nnf
         (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            ~skolem_pred:true file))
  in
  match Or_error.try_with read with
  | Error e ->
      printf "%s: not read, skipped (%s)\n%!" file
        (String.prefix (Error.to_string_hum e) 160)
  | Ok _ ->
      let run by_disjunct =
        reset_counters ();
        let p = read () in
        let t0 = Time_float.now () in
        let q = normalized ~by_disjunct p in
        let dt = Time_float.diff (Time_float.now ()) t0 in
        (q, Time_float.Span.to_sec dt, Atomic.get Ident.tvar_count)
      in
      let pold, told, dold = run false in
      let pnew, tnew, dnew = run true in
      let exi_senv = PCSP.Problem.senv_of pold in
      let fenv = PCSP.Problem.fenv_of pold in
      let view (uni_senv, ps, ns, phi) =
        let head =
          String.concat ~sep:"|"
            (List.map ~f:Logic.Term.str_of (Set.to_list ps)
            @ ("<-" :: List.map ~f:Logic.Term.str_of (Set.to_list ns)))
        in
        let old_phi = Logic.ExtTerm.to_old_fml exi_senv uni_senv phi in
        (head, keys (Formula.disjuncts_of old_phi), old_phi)
      in
      let co = List.map ~f:view (Set.to_list (PCSP.Problem.clauses_of pold)) in
      let cn = List.map ~f:view (Set.to_list (PCSP.Problem.clauses_of pnew)) in
      let alpha = ref 0 and z3 = ref 0 and bad = ref 0 in
      let partner side other =
        List.iter side ~f:(fun (h, k, phi) ->
            let same_head = List.filter other ~f:(fun (h', _, _) -> String.equal h h') in
            if List.exists same_head ~f:(fun (_, k', _) -> Set.equal k k') then
              incr alpha
            else if
              List.exists same_head ~f:(fun (_, _, phi') ->
                  equivalent ~fenv phi phi')
            then incr z3
            else (
              incr bad;
              printf "  no partner: %s\n%!" (String.prefix h 200)))
      in
      partner cn co;
      partner co cn;
      check (file ^ ": every clause has an equivalent partner") (!bad = 0);
      printf
        "%s: clauses whole %d by-disjunct %d; partners alpha %d z3 %d none \
         %d; time whole %.2f s by-disjunct %.2f s; tvar draws whole %d \
         by-disjunct %d\n\
         %!"
        file (List.length co) (List.length cn) !alpha !z3 !bad told tnew dold
        dnew

(* [NPA_ONLY=whole|disjunct FILE]: normalise FILE with one side only, under
   the phase-time account, for a profile; nothing is compared *)
let only_one side file =
  Common.PhaseTime.enable ();
  let p =
    PCSP.Problem.to_cnf
      (PCSP.Problem.to_nnf
         (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            ~skolem_pred:true file))
  in
  let q = normalized ~by_disjunct:(String.equal side "disjunct") p in
  printf "%s %s: %d clauses\n%!" side file
    (Set.length (PCSP.Problem.clauses_of q))

let () =
  (match Sys.getenv "NPA_ONLY" with
  | Some side ->
      List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:(only_one side);
      exit 0
  | None -> ());
  Random.init 20261010;
  part1 2000;
  List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:(fun file ->
      match Or_error.try_with (fun () -> compare_file file) with
      | Ok () -> ()
      | Error e ->
          printf "%s: raised, skipped (%s)\n%!" file
            (String.prefix (Error.to_string_hum e) 160));
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures = 0 then printf "OK\n" else exit 1
