(* Check of the muCLP optimizer's removal of irrelevant argument positions
   ([elim_irrelevant_args]), with Z3 only for the acyclic equivalence checks.

   A position is irrelevant when its parameter occurs free in the body only inside argument
   terms at irrelevant positions; removing the greatest such set (and the quantifiers left
   vacuous) preserves every predicate's meaning restricted to the kept positions, for least
   and greatest fixpoints.  Checked here:
   - on the nested-loop shape (SPLIT.hes: an inner loop's self-call quantified over a
     havocked variable nothing reads), the havocked position is removed everywhere, no
     quantifier is left inside the loop bodies, and the erasure that runs afterwards makes
     no fresh predicate, so no copy of the recursion appears beside the original;
   - on acyclic problems, each predicate's inlined body is equivalent (Z3 validity) to the
     inlined body of the output's predicate on the kept positions;
   - negative controls: a position read by a constraint, one passed on to a read position
     (through a chain), and one passed to a predicate outside the problem are kept; a
     position whose parameter is shadowed by an inner binder of the same name is removed;
   - the field loads from JSON and its default is off.

   Usage: irrelevant_args.exe SPLIT.hes
   (benchmarks/muCLP/simple/erase_split_nested_loop_valid.hes); one line per check, a tally,
   exit 1 on a failure. *)
open Core
open Ast
open Ast.LogicOld

let cfg ~irr =
  MuCLP.Optimizer.Config.
    {
      enable = true;
      quantifier_erasure =
        Erase
          {
            keep_query_binder = true;
            same_scc_calls = Keep_same_scc_if_grows;
            made_bodies = Copy_and_erase;
          };
      elim_irrelevant_args = irr;
      inline_cycle_passthrough = No_passthrough;
      passthrough_growth_bound = None;
      passthrough_size_cap = None;
      one_point_quantifiers = false;
      one_point_split = false;
      one_point_split_factor = false;
      one_point_linear_real = false;
      one_point_linear_real_atomic = false;
      verbose = false;
    }

let optimize ~irr m =
  let (module O : MuCLP.Optimizer.OptimizerType) =
    MuCLP.Optimizer.make (cfg ~irr)
  in
  O.f ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true
    (MuCLP.Problem.simplify m)

let ok = ref 0
let failed = ref 0

let check name b =
  if b then incr ok else incr failed;
  printf "%s %s\n%!" (if b then "ok" else "FAIL") name

let find m name =
  List.find m.MuCLP.Problem.preds ~f:(fun p ->
      String.equal (Ident.name_of_pvar p.MuCLP.Pred.name) name)

(* the acyclic problems' bodies, inlined down to first-order formulas *)
let rec inline m fml =
  Formula.map_atom fml ~f:(function
    | Atom.App (Predicate.Var (p, _), args, _) as atm -> (
        match
          List.find m.MuCLP.Problem.preds ~f:(fun q ->
              Stdlib.(q.MuCLP.Pred.name = p))
        with
        | Some q ->
            inline m
              (Formula.subst
                 (Map.Poly.of_alist_exn
                    (List.zip_exn (List.map ~f:fst q.args) args))
                 q.body)
        | None -> Formula.mk_atom atm)
    | atm -> Formula.mk_atom atm)

let valid fml =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
      (LogicOld.get_fenv ()) fml
  with
  | `Valid -> true
  | _ -> false

let arity m name =
  Option.value_map (find m name) ~default:(-1) ~f:(fun p -> List.length p.args)

let acyclic_checks () =
  (* R's w is unread, so Q's v (passed only to R's w) is irrelevant; P's y and z occur in
     Q's read first argument [y + z], so both are kept although z's own position is the
     irrelevant one, and P's x is read by x > 0; S's a is read and also passed to R; T's t is
     shadowed by an inner binder of the same name, so the outer one is unread. *)
  let src =
    {|forall (x: int) (y: int) (z: int) (a: int) (t: int). (P x y z /\ S a) \/ T t
s.t.
P (x: int) (y: int) (z: int): bool =mu x > 0 /\ Q (y + z) z;
Q (u: int) (v: int): bool =mu u > 3 \/ R (v + 1);
R (w: int): bool =mu true;
S (a: int): bool =mu a >= 0 /\ R a;
T (t: int): bool =nu exists (t: int). t = 5 /\ U t;
U (s: int): bool =nu s > 2;|}
  in
  let m =
    Or_error.ok_exn (MuCLP.Util.from_string ~print:(fun _ -> ()) src)
  in
  let module E = MuCLP.Optimizer.Make (struct
    let config = cfg ~irr:true
  end) in
  let out = E.EraseIrrelevantArgs.optimize m in
  check "acyclic: R's unread argument removed" (arity out "R" = 0);
  check "acyclic: Q's argument passed only to R removed, the read one kept"
    (arity out "Q" = 1);
  check "acyclic: P keeps x, and y and z (both read through Q's first argument)"
    (arity out "P" = 3);
  check "acyclic: S keeps its read argument" (arity out "S" = 1);
  check "acyclic: T's shadowed parameter removed" (arity out "T" = 0);
  check "acyclic: U keeps its read argument" (arity out "U" = 1);
  List.iter m.preds ~f:(fun p ->
      let name = Ident.name_of_pvar p.name in
      match find out name with
      | None -> check ("acyclic: " ^ name ^ " kept") false
      | Some q ->
          let lhs = inline m p.body and rhs = inline out q.body in
          check
            ("acyclic: " ^ name ^ " has the same meaning on the kept positions")
            (Set.is_subset (Formula.tvs_of rhs)
               ~of_:(Set.Poly.of_list (List.map ~f:fst q.args))
            && valid (Formula.mk_iff lhs rhs)));
  check "acyclic: the query is equivalent"
    (valid (Formula.mk_iff (inline m m.query) (inline out out.query)))

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ split ] ->
      let m =
        Or_error.ok_exn (MuCLP.Util.from_file ~print:(fun _ -> ()) split)
      in
      let p0 = Atomic.get Ident.pvar_count
      and t0 = Atomic.get Ident.tvar_count in
      let base = optimize ~irr:false m in
      Atomic.set Ident.pvar_count p0;
      Atomic.set Ident.tvar_count t0;
      let out = optimize ~irr:true m in
      let has_fresh m =
        List.exists m.MuCLP.Problem.preds ~f:(fun p ->
            String.is_prefix (Ident.name_of_pvar p.name) ~prefix:"#")
      in
      let quantified_body m name =
        Option.value_map (find m name) ~default:true ~f:(fun p ->
            not (Formula.is_quantifier_free p.body))
      in
      check "split control: without the pass the erasure makes a fresh predicate"
        (has_fresh base);
      check "split: with the pass no fresh predicate is made" (not (has_fresh out));
      check "split: L9 loses the havocked position" (arity out "L9" = 3);
      check "split: L11 loses the position it only passed on" (arity out "L11" = 2);
      check "split: no quantifier left in L9's body" (not (quantified_body out "L9"));
      acyclic_checks ();
      let load s =
        MuCLP.Optimizer.Config.of_yojson (Yojson.Safe.from_string s)
      in
      check "config: the field loads from JSON"
        (match load {|{"elim_irrelevant_args":true}|} with
        | Ok { elim_irrelevant_args = true; _ } -> true
        | _ -> false);
      check "config: the field is on by default"
        (match load {|{}|} with
        | Ok { elim_irrelevant_args = true; _ } -> true
        | _ -> false);
      check "config: the field can be turned off"
        (match load {|{"elim_irrelevant_args":false}|} with
        | Ok { elim_irrelevant_args = false; _ } -> true
        | _ -> false);
      printf "%d ok, %d failed\n" !ok !failed;
      if !failed > 0 then exit 1
  | _ ->
      eprintf "usage: irrelevant_args.exe SPLIT.hes\n";
      exit 2
