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
   - the field loads from JSON and its default is off;
   - the determined-argument removal ([erase_determined_args]): a position every
     application fills with one term of the other arguments is removed and recorded, its
     constraint read through the term; a position the loop's own call does not preserve,
     or that two outer applications fill differently, is kept; the field is off by default.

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
      erase_determined_args = false;
      inline_cycle_passthrough = No_passthrough;
      passthrough_growth_bound = None;
      passthrough_size_cap = None;
      one_point_quantifiers = false;
      one_point_split = false;
      one_point_split_factor = false;
      one_point_linear_real = false;
      one_point_linear_real_atomic = false;
      topbot_exact_qe = false;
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

(* The determined-argument removal ([erase_determined_args], [EraseDeterminedArgs]):
   a position every application fills with one term of the other arguments goes, its
   parameter replaced by the term; a position whose term the loop's own call does not
   preserve, or which two outer applications fill with different terms, is kept. *)
let determined_checks () =
  (* L carries v = a + i through its loop unchanged beside a and i: determined.  M's
     loop changes i, so M's v = i + i is not preserved: kept.  N is applied with i + 1
     and with i + 2: kept.  K (least fixpoint) carries its duplicate b = c unchanged:
     determined as a copy. *)
  let src =
    {|forall (i: int) (a: int) (n: int) (c: int). L i a (a + i) n /\ M i (i + i) /\ N i (i + 1) /\ N i (i + 2) /\ K c c n
s.t.
L (i: int) (a: int) (v: int) (n: int): bool =nu v > n \/ L i a v (n + 1);
M (i: int) (v: int): bool =nu v > 0 \/ M (i + 1) v;
N (i: int) (v: int): bool =nu v > i;
K (b: int) (c: int) (n: int): bool =mu b = c /\ (n <= 0 \/ K b c (n - 1));|}
  in
  let m =
    Or_error.ok_exn (MuCLP.Util.from_string ~print:(fun _ -> ()) src)
  in
  let module E = MuCLP.Optimizer.Make (struct
    let config =
      { (cfg ~irr:false) with MuCLP.Optimizer.Config.erase_determined_args = true }
  end) in
  let record = ref [] in
  let out = E.EraseDeterminedArgs.optimize ~record m in
  check "determined: L loses v (a + i carried unchanged)" (arity out "L" = 3);
  check "determined: M keeps v (its loop changes i)" (arity out "M" = 2);
  check "determined: N keeps v (two different outer terms)" (arity out "N" = 2);
  check "determined: K loses its copy position" (arity out "K" = 2);
  check "determined: two positions recorded"
    (List.length !record = 2
    && List.exists !record ~f:(fun (p, x, _) ->
           String.equal (Ident.name_of_pvar p) "L"
           && String.equal (Ident.name_of_tvar x) "v"));
  (* L's body, with v put back as the recorded term, is the output's body with the
     erased application widened back: compare the parts free of predicates *)
  (match (find m "L", find out "L") with
  | Some p, Some q ->
      let t =
        List.find_map_exn !record ~f:(fun (r, x, t) ->
            if String.equal (Ident.name_of_pvar r) "L" then Some (x, t) else None)
      in
      let strip phi =
        Formula.map_atom phi ~f:(function
          | Atom.App (Predicate.Var _, _, _) -> Formula.mk_false ()
          | atm -> Formula.mk_atom atm)
      in
      check "determined: L's constraint is v > n with v replaced by a + i"
        (valid
           (Formula.mk_iff
              (Formula.subst (Map.Poly.singleton (fst t) (snd t)) (strip p.body))
              (strip q.body)))
  | _ -> check "determined: L kept" false);
  (* R carries w = a + i through its inner arm unchanged and recomputes it with
     i + 1 in its outer arm, the shape of an array read hoisted out of an inner
     loop.  The entry application fixes i to 0, so no term over bare variables
     offers w = a + i there: only the second draw, from R's own outer
     application with its term basis (i + 1 is the basis of i), finds it, and
     the entry passes it as a + 0, equal to a + i at i = 0 after the
     simplifier.  S has the same shape but its inner arm changes i: kept. *)
  let src2 =
    {|forall (a: int) (n: int). R (a + 0) 0 a n /\ S (a + 0) 0 a n
s.t.
R (w: int) (i: int) (a: int) (n: int): bool =nu (w > n \/ R w i a (n + 1)) /\ (w <= n \/ R (a + (i + 1)) (i + 1) a n);
S (w: int) (i: int) (a: int) (n: int): bool =nu (w > n \/ S w (i + 2) a (n + 1)) /\ (w <= n \/ S (a + (i + 1)) (i + 1) a n);|}
  in
  let m2 =
    Or_error.ok_exn (MuCLP.Util.from_string ~print:(fun _ -> ()) src2)
  in
  let out2 = E.EraseDeterminedArgs.optimize m2 in
  check "determined: R loses w (second draw, from its own application)"
    (arity out2 "R" = 3);
  check "determined: S keeps w (its inner arm changes i)" (arity out2 "S" = 4);
  let load s = MuCLP.Optimizer.Config.of_yojson (Yojson.Safe.from_string s) in
  check "determined config: off by default"
    (match load {|{}|} with
    | Ok { erase_determined_args = false; _ } -> true
    | _ -> false);
  check "determined config: loads from JSON"
    (match load {|{"erase_determined_args":true}|} with
    | Ok { erase_determined_args = true; _ } -> true
    | _ -> false)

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
      determined_checks ();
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
