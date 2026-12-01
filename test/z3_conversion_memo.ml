(* Do the three exact speedups of the Z3 boundary leave what Z3 is given, and
   so what it answers, as it was?

   (a) The conversion memo ([Z3interface.conversion_memo]): within one
       conversion, a Bool, Int or Real constant and an integer or rational
       numeral are made once.  On random formulas (Int, Real and Bool atoms,
       one name at two sorts, one value as an integer and as a rational,
       quantifiers binding a name that is also free, if-then-else) converted
       into one context with the memo off and on, the two terms are the same
       hash-consed Z3 term (equal, same identifier).
   (b) The conjunct memo ([Z3interface.with_conjunct_memo]): runs of
       questions sharing a physical prefix of conjuncts (linear rows over
       integers or reals, with repeated, [true], [false] and complementary
       conjuncts mixed in) asked through [Z3interface.check_sat] with and
       without it get the same answer whenever both decide, the memo reuses
       some conjunct, and for every question the n-ary conjunction and the
       binary nest simplify ([Z3.Expr.simplify], Z3's rewriter) to the same
       term.
   (c) The empty-environment skip of the finite expansion
       ([finite_expansion_skip_empty]): the same answers with it on and off.
   (d) With LP_REPLAY=<file> (a COAR_DUMP_LEX_RANKING dump), every question
       set is replayed through [RankingCheck.lex_ranking] as MuStrat's
       candidate asks it, with all three off and all three on, interleaved:
       the same number of components (or none) each way, and each way's time.
   (g) The shared-subterm memo (see [shared_identity] below).
   Mutants that must be caught: a conversion memo keying a constant by its
   name alone, a conjunct memo reusing terms by position, and a shared-subterm
   memo consulted under binders. *)

open Core
open Ast
open Ast.LogicOld
module ZI = Z3Smt.Z3interface
module R = PCSatCommon.RankingCheck

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let st = Random.State.make [| 20261026 |]
let rnd k = Random.State.int st k

let var name s = Term.mk_var (Ident.Tvar name) s
let int_v i = var (sprintf "x%d" i) T_int.SInt
let real_v i = var (sprintf "x%d" i) T_real.SReal (* the same names at Real *)

let rec int_term d =
  match if d = 0 then rnd 2 else rnd 5 with
  | 0 -> int_v (rnd 4)
  | 1 -> T_int.mk_int (Z.of_int (rnd 7 - 3))
  | 2 -> T_int.mk_add (int_term (d - 1)) (int_term (d - 1))
  | 3 -> T_int.mk_mul (T_int.mk_int (Z.of_int (rnd 5 - 2))) (int_term (d - 1))
  | _ -> T_bool.mk_if_then_else (T_bool.of_formula (formula (d - 1))) (int_term (d - 1)) (int_term (d - 1))

and real_term d =
  match if d = 0 then rnd 2 else rnd 4 with
  | 0 -> real_v (rnd 4)
  | 1 -> T_real.mk_real (Q.of_ints (rnd 7 - 3) (1 + rnd 2))
  | 2 -> T_real.mk_radd (real_term (d - 1)) (real_term (d - 1))
  | _ -> T_real.mk_rmul (T_real.mk_real (Q.of_int (rnd 5 - 2))) (real_term (d - 1))

and formula d =
  match if d = 0 then rnd 3 else rnd 8 with
  | 0 -> Formula.leq (int_term d) (int_term d)
  | 1 -> Formula.eq (real_term d) (real_term d)
  | 2 -> Formula.mk_atom (Atom.of_bool_var (Ident.Tvar (sprintf "b%d" (rnd 2))))
  | 3 -> Formula.mk_and (formula (d - 1)) (formula (d - 1))
  | 4 -> Formula.mk_or (formula (d - 1)) (formula (d - 1))
  | 5 -> Formula.mk_neg (formula (d - 1))
  | 6 ->
      Formula.mk_forall [ (Ident.Tvar (sprintf "x%d" (rnd 4)), T_int.SInt) ] (formula (d - 1))
  | _ -> Formula.mk_exists [ (Ident.Tvar (sprintf "x%d" (rnd 4)), T_real.SReal) ] (formula (d - 1))

(* (a) *)
let conversion_identity ~mutant k =
  let ctx = Z3.mk_context [] in
  let disagree = ref 0 in
  Atomic.set ZI.conv_memo_mutant_ignore_sort mutant;
  for _ = 1 to k do
    let phi = formula 4 in
    let conv on =
      ZI.set_conversion_memo on;
      try Some (ZI.of_formula_with_z3fenv ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty phi)
      with exn when not (Common.Timer.is_async exn) -> None
    in
    let off = conv false in
    let on = conv true in
    let same =
      match (off, on) with
      | Some a, Some b -> Z3.Expr.equal a b && Z3.AST.get_id (Z3.Expr.ast_of_expr a) = Z3.AST.get_id (Z3.Expr.ast_of_expr b)
      | None, None -> true (* a bound name met at another sort: refused both ways *)
      | _ -> false
    in
    if not same then incr disagree;
    if not mutant then check (sprintf "(a) the same term: %s" (Formula.str_of phi)) same
  done;
  Atomic.set ZI.conv_memo_mutant_ignore_sort false;
  ZI.set_conversion_memo true;
  !disagree

(* (g) The shared-subterm memo ([Z3interface.of_term]): a formula whose
   terms are built by sharing -- each level's integer term and array mentions
   the previous level's twice, as a substitution of arguments into a body
   builds them, so the tree is exponentially larger than the graph -- with
   copies of a shared term both free and under a quantifier binding one of
   its variables, converted with the memo off and on (consulted from the
   first compound term): the same term with the same identifier.  The mutant
   that consults the memo under binders too must disagree somewhere. *)
let shared_formula () =
  let x i = int_v i in
  let arr = Term.mk_var (Ident.Tvar "a") (T_array.SArray (T_int.SInt, T_int.SInt)) in
  let depth = 6 + rnd 6 in
  let rec go k t a acc =
    if k = 0 then (t, a, acc)
    else
      let c = T_int.mk_int (Z.of_int (rnd 5 - 2)) in
      let t' =
        match rnd 3 with
        | 0 -> T_int.mk_add t (T_int.mk_mul c t)
        | 1 -> T_bool.mk_if_then_else (T_bool.of_formula (Formula.leq t (x (rnd 4)))) t (T_int.mk_add t c)
        | _ -> T_int.mk_add (T_array.mk_select T_int.SInt T_int.SInt a t) t
      in
      let a' = T_array.mk_store T_int.SInt T_int.SInt a t (T_array.mk_select T_int.SInt T_int.SInt a t) in
      let atom = if rnd 2 = 0 then Formula.leq t' (x (rnd 4)) else Formula.eq (T_array.mk_select T_int.SInt T_int.SInt a' t') c in
      go (k - 1) t' a' (atom :: acc)
  in
  let t, a, atoms = go depth (x (rnd 4)) arr [] in
  let free = Formula.and_of (Formula.geq t (T_int.mk_int Z.zero) :: atoms) in
  let bound =
    Formula.mk_forall [ (Ident.Tvar (sprintf "x%d" (rnd 4)), T_int.SInt) ]
      (Formula.eq (T_array.mk_select T_int.SInt T_int.SInt a t) t)
  in
  if rnd 2 = 0 then Formula.mk_and free bound else Formula.mk_and bound free

let shared_identity ~mutant k =
  let ctx = Z3.mk_context [] in
  let disagree = ref 0 in
  let after = Atomic.get ZI.conversion_share_after in
  Atomic.set ZI.conversion_share_after 0;
  Atomic.set ZI.conv_share_mutant_under_binders mutant;
  for _ = 1 to k do
    let phi = shared_formula () in
    let conv on =
      ZI.set_conversion_share_memo on;
      try Some (ZI.of_formula_with_z3fenv ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty phi)
      with exn when not (Common.Timer.is_async exn) -> None
    in
    let off = conv false in
    let on = conv true in
    let same =
      match (off, on) with
      | Some a, Some b -> Z3.Expr.equal a b && Z3.AST.get_id (Z3.Expr.ast_of_expr a) = Z3.AST.get_id (Z3.Expr.ast_of_expr b)
      | None, None -> true
      | _ -> false
    in
    if not same then incr disagree;
    if not mutant then check (sprintf "(g) the same term: %s" (Formula.str_of phi)) same
  done;
  Atomic.set ZI.conv_share_mutant_under_binders false;
  Atomic.set ZI.conversion_share_after after;
  ZI.set_conversion_share_memo true;
  !disagree

(* a random linear row over [n] positions of sort [s] *)
let row s =
  let v i = if Term.is_real_sort s then real_v i else int_v i in
  let num k = if Term.is_real_sort s then T_real.mk_real (Q.of_int k) else T_int.mk_int (Z.of_int k) in
  let add a b = if Term.is_real_sort s then T_real.mk_radd a b else T_int.mk_add a b in
  let mul k t = if Term.is_real_sort s then T_real.mk_rmul (num k) t else T_int.mk_mul (num k) t in
  let lhs = List.fold (List.init 4 ~f:Fn.id) ~init:(num 0) ~f:(fun acc i -> add acc (mul (rnd 5 - 2) (v i))) in
  match rnd 3 with
  | 0 -> Formula.leq lhs (num (rnd 9 - 4))
  | 1 -> Formula.geq lhs (num (rnd 9 - 4))
  | _ -> Formula.eq lhs (num (rnd 5 - 2))

(* a left-nested chain built with [mk_and] (so [true], [false] and repeats
   stay in it, which [and_of] would drop) *)
let chain = function
  | [] -> Formula.mk_true ()
  | p :: ps -> List.fold ps ~init:p ~f:Formula.mk_and

let answer phi =
  match ZI.check_sat ~timeout:(Some 5000) ~id:None (get_fenv ()) [ phi ] with
  | `Sat _ -> `Sat
  | `Unsat -> `Unsat
  | _ -> `Unknown
  | exception exn when not (Common.Timer.is_async exn) -> `Raised

(* (b): [k] runs of questions; returns the number of disagreements *)
let conjunct_runs ~mutant k =
  Atomic.set ZI.conjunct_memo_mutant_by_position mutant;
  let disagree = ref 0 in
  let ctx = Z3.mk_context [] in
  for run = 1 to k do
    let s = if run % 2 = 0 then T_real.SReal else T_int.SInt in
    let prefix =
      List.init (1 + rnd 6) ~f:(fun _ -> row s)
      |> fun ps ->
      (* a repeated row, a [true], a complementary pair, sometimes *)
      match rnd 4 with
      | 0 -> ps @ [ List.hd_exn ps ]
      | 1 -> ps @ [ Formula.mk_true () ]
      | 2 -> ps @ [ Formula.mk_neg (List.hd_exn ps) ]
      | _ -> ps
    in
    let questions =
      List.init (2 + rnd 4) ~f:(fun _ ->
          let suffix =
            List.init (1 + rnd 3) ~f:(fun _ -> if rnd 10 = 0 then Formula.mk_false () else row s)
          in
          chain (prefix @ suffix))
    in
    let plain = List.map questions ~f:answer in
    let memo = ZI.with_conjunct_memo (fun () -> List.map questions ~f:answer) in
    List.iteri (List.zip_exn plain memo) ~f:(fun i (a, b) ->
        let agree = match (a, b) with `Unknown, _ | _, `Unknown -> true | _ -> Poly.equal a b in
        if not agree then incr disagree;
        if not mutant then check (sprintf "(b) run %d question %d: the same answer" run i) agree);
    if not mutant then
      List.iter questions ~f:(fun q ->
          let conv flat =
            ZI.set_flat_and_or flat;
            let e = ZI.of_formula_with_z3fenv ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty q in
            ZI.set_flat_and_or false;
            Z3.Expr.simplify e None
          in
          check (sprintf "(b) run %d: n-ary and binary simplify alike" run)
            (Z3.Expr.equal (conv false) (conv true)))
  done;
  Atomic.set ZI.conjunct_memo_mutant_by_position false;
  !disagree

(* (c) *)
let finite_skip k =
  for _ = 1 to k do
    let phi = formula 3 in
    let ask on =
      ZI.set_finite_expansion_skip_empty on;
      answer phi
    in
    let a = ask false and b = ask true in
    check "(c) the same answer with the skip"
      (match (a, b) with `Unknown, _ | _, `Unknown -> true | _ -> Poly.equal a b)
  done;
  ZI.set_finite_expansion_skip_empty true

(* (e) the model left unread: [is_sat] and [is_valid] answer alike with the
   switch on and off; a question asked without the declaration still gets
   its model; the skip happened *)
let model_unread k =
  let skips0 = Atomic.get ZI.model_skips in
  for _ = 1 to k do
    let phi = formula 3 in
    let ask on f =
      ZI.set_model_unread on;
      try Some (f ()) with exn when not (Common.Timer.is_async exn) -> None
    in
    let sat () = ZI.is_sat ~timeout:(Some 5000) ~id:None (get_fenv ()) phi in
    let valid () = ZI.is_valid ~timeout:(Some 5000) ~id:None (get_fenv ()) phi in
    check "(e) is_sat alike" (Option.equal Bool.equal (ask false sat) (ask true sat));
    check "(e) is_valid alike" (Option.equal Bool.equal (ask false valid) (ask true valid))
  done;
  ZI.set_model_unread true;
  let skipped = Atomic.get ZI.model_skips - skips0 in
  check (sprintf "(e) some model was skipped (%d)" skipped) (skipped > 0)

(* a satisfiable question with a free variable asked without the declaration
   must come back with a model naming it *)
let model_kept () =
  let phi = Formula.geq (int_v 0) (T_int.mk_int (Z.of_int 3)) in
  match ZI.check_sat ~timeout:(Some 5000) ~id:None (get_fenv ()) [ phi ] with
  | `Sat (_ :: _) -> true
  | _ -> false

(* (f) the parameter sets kept per instance: the same answers with the memo
   on and off, under budgets that change from question to question *)
let params_memo k =
  for i = 1 to k do
    let phi = formula 3 in
    let ask on =
      ZI.set_params_memo on;
      match
        ZI.check_sat ~timeout:(Some (3000 + (1000 * (i % 3)))) ~id:None (get_fenv ()) [ phi ]
      with
      | `Sat _ -> `Sat
      | `Unsat -> `Unsat
      | _ -> `Unknown
      | exception exn when not (Common.Timer.is_async exn) -> `Raised
    in
    let a = ask false and b = ask true in
    check "(f) the same answer with the parameter sets kept"
      (match (a, b) with `Unknown, _ | _, `Unknown -> true | _ -> Poly.equal a b)
  done;
  ZI.set_params_memo true

(* (d) *)
let parse_line line =
  match String.lsplit2 line ~on:'|' with
  | None -> None
  | Some (hd, tl) -> (
      match String.split (String.strip hd) ~on:' ' with
      | [ n; depth; bound; direct ] ->
          let region str =
            List.filter_map (String.split (String.strip str) ~on:' ') ~f:(fun row ->
                match String.lsplit2 row ~on:':' with
                | Some (ks, b) ->
                    Some (List.map (String.split ks ~on:',') ~f:Z.of_string, Z.of_string b)
                | None -> None)
          in
          let regions =
            List.filter_map (String.split tl ~on:';') ~f:(fun r ->
                match region r with [] -> None | rows -> Some rows)
          in
          Some
            ( Int.of_string n,
              Int.of_string depth,
              (if String.equal bound "-" then None else Some (Z.of_string bound)),
              Bool.of_string direct,
              regions )
      | _ -> None)

let replay file =
  let tot = Array.create ~len:2 0. in
  List.iteri (In_channel.read_lines file) ~f:(fun k line ->
      match parse_line line with
      | None -> ()
      | Some (n, depth, coef_bound, direct_points, regions) ->
          let way on =
            ZI.set_conversion_memo on;
            ZI.set_finite_expansion_skip_empty on;
            let t = Common.PhaseTime.now () in
            let run () =
              match coef_bound with
              | None -> R.lex_ranking ~rational:true ~direct_points ~depth ~n regions
              | Some b -> R.lex_ranking ~coef_bound:b ~direct_points ~depth ~n regions
            in
            let r =
              Common.PhaseTime.with_phase (if on then "on" else "off") (fun () ->
                  if on then ZI.with_conjunct_memo run else run ())
            in
            let dt = Common.PhaseTime.now () -. t in
            let i = if on then 1 else 0 in
            tot.(i) <- tot.(i) +. dt;
            (Option.map r ~f:List.length, dt)
          in
          let a = way false in
          let b = way true in
          let str = function None -> "none" | Some d -> sprintf "%d comp" d in
          check (sprintf "(d) set %d: the same component count" k)
            (Option.equal Int.equal (fst a) (fst b));
          printf "set %d: n %d, %d regions, bound %s: off %s %.2f s; on %s %.2f s\n%!" k n
            (List.length regions)
            (match coef_bound with None -> "-" | Some b -> Z.to_string b)
            (str (fst a)) (snd a) (str (fst b)) (snd b));
  printf "replay: off %.2f s, on %.2f s\n" tot.(0) tot.(1)

let () =
  (match Sys.getenv "LP_REPLAY" with
  | Some file when not (String.is_empty file) ->
      Common.PhaseTime.enable ();
      replay file
  | _ ->
      ignore (conversion_identity ~mutant:false 1500);
      let caught_a = conversion_identity ~mutant:true 300 in
      check (sprintf "(a) the name-only mutant is caught (%d)" caught_a) (caught_a > 0);
      let h0 = Atomic.get ZI.conjunct_memo_hits in
      ignore (conjunct_runs ~mutant:false 200);
      let hits = Atomic.get ZI.conjunct_memo_hits - h0 in
      check (sprintf "(b) the conjunct memo reused some conjunct (%d)" hits) (hits > 0);
      let caught_b = conjunct_runs ~mutant:true 200 in
      check (sprintf "(b) the by-position mutant is caught (%d)" caught_b) (caught_b > 0);
      let h0 = Atomic.get ZI.conv_share_hits in
      ignore (shared_identity ~mutant:false 300);
      let share_hits = Atomic.get ZI.conv_share_hits - h0 in
      check (sprintf "(g) the shared-subterm memo found some term (%d)" share_hits) (share_hits > 0);
      let caught_g = shared_identity ~mutant:true 300 in
      check (sprintf "(g) the under-binders mutant is caught (%d)" caught_g) (caught_g > 0);
      finite_skip 300;
      model_unread 300;
      params_memo 300;
      check "(e) a model is kept without the declaration" (model_kept ());
      Atomic.set ZI.model_unread_mutant_always true;
      let mutant_e = not (model_kept ()) in
      Atomic.set ZI.model_unread_mutant_always false;
      check "(e) the always-skip mutant is caught" mutant_e;
      printf "conversion memo hits %d; conjunct memo hits %d, misses %d; mutants caught %d, %d\n"
        (Atomic.get ZI.conv_memo_hits) (Atomic.get ZI.conjunct_memo_hits)
        (Atomic.get ZI.conjunct_memo_misses) caught_a caught_b);
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
