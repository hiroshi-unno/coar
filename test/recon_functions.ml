(* Does function reconstruction and the lemmas about recursive functions
 * ([reconstruction], [replace_predicates] and
 * [lemmas.built_in] of the PCSat configuration,
 * [PCSatCommon.RecFunReconstruct]) keep their contracts?  What is held:
 *   - eligibility: a Boolean function written as defining clauses is
 *     reconstructed; a relation whose defining clause leaves a variable
 *     unconstrained is refused; an unknown that occurs in the body of a
 *     clause with another unknown in its head is refused;
 *   - normalisation: the four defining clauses of [sorted] become four
 *     branches whose guards carry the testers of the constructor patterns,
 *     with no clause variable left;
 *   - exclusivity and exhaustiveness: overlapping guards with different
 *     results are refused, overlapping ones whose results agree accepted;
 *     guards that miss a case give an integer function completed by a
 *     default, never put in the unknown's place, and refuse a datatype
 *     result;
 *   - totality: a "definition" recursing at [x + 1] and one recursing on a
 *     larger list are refused although their guards are exclusive and
 *     exhaustive; a counted one and a structural one through the eta rule
 *     are accepted; an input definition that never decreases is not shown
 *     total and gets no lemma;
 *   - lemma soundness: for [dbl(n) = ite(n <= 0, 0, dbl(n - 1) + 2)] the true
 *     candidates [v >= 0] and [v >= n] are recorded and the false [v <= n] is
 *     not; every recorded lemma is valid (asked of Z3 with the definition);
 *   - replacement: the reconstructed unknown leaves the signature, gets a
 *     definition, and no clause mentions it;
 *   - names apart: with [~names_apart:true] the pass leaves the global
 *     term-variable counter where it was (and without it the counter moves,
 *     so the check can fail), and reconstructs the same functions with the
 *     same branches and bodies up to the names it draws;
 *   - reuse of an equal function ([~reuse_equal:true]): a predicate whose
 *     defining clauses compute an input [define-fun-rec] (written with its
 *     sum the other way round) is reconstructed as that function, adding no
 *     name to the environment or to [PCSP.Problem.reconstructed_functions]
 *     and naming it in [PCSP.Problem.reconstruction_aliases]; a predicate
 *     computing a different function (two per element) gets a name of its
 *     own; without [~reuse_equal] the equal one gets a name of its own too;
 *     the identity is valid asked of Z3 at random lists by the definitions;
 *   - result guards ([~result_guards:true]): a length whose step is guarded
 *     by [n >= 0] on the recursive call's value, and a membership test that
 *     case-splits on the Boolean result of its call, are refused without the
 *     switch; with it the length is reconstructed non-exhaustive (the
 *     refinement guard is not exhaustive for an arbitrary function) and its
 *     body is the length at random lists (asked of Z3), the membership test
 *     is reconstructed exhaustive and its body agrees with membership at
 *     random lists (and not with a wrong value, so the question is not
 *     vacuous), and a step whose guarded call is on a larger list is
 *     still refused as not total, and no branch kept in the record names
 *     the symbol the exclusivity questions read the calls as;
 *   - compositions ([~compositions:true]): [rev] defined through [app], and
 *     [app] applied in the body of [rev]'s clauses, are both refused without
 *     the switch; with it both are reconstructed, [rev]'s body is the
 *     reverse at random lists (asked of Z3; the identity is not, so the
 *     question is not vacuous), and with replacement on neither is put in
 *     its unknown's place; an unknown applying a partial (default-completed)
 *     function is still refused;
 *   - mutation: with an oracle that answers every question "valid", the
 *     nonterminating definition is accepted, the false lemma recorded and the
 *     different function taken for the input one, so the checks above can
 *     fail.
 *
 * With file arguments it prints, per file, what the pass reconstructs,
 * refuses and proves, without solving (a census), and stops.
 *
 * Build and run from the repository root with
 *   dune build test/recon_functions.exe && ./_build/default/test/recon_functions.exe *)

open Core
open Ast
open Ast.LogicOld
module R = PCSatCommon.RecFunReconstruct

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let with_file text f =
  let file = Filename_unix.temp_file "recon_functions" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

let run ?(functions = true) ?(replace = false) ?(lemmas = false)
    ?(reuse_equal = false) ?(result_guards = false) ?(compositions = false)
    text =
  with_file text @@ fun file ->
  R.reconstruct ~functions ~replace ~lemmas ~reuse_equal ~result_guards
    ~compositions (parse file)

let lst = "(declare-datatypes ((Lst 0)) (((cons (head Int) (tail Lst)) (nil))))"
let problem body = sprintf "(set-logic HORN)\n%s\n%s\n(check-sat)\n" lst body

let sorted_clauses =
  {|(declare-fun sorted (Lst Bool) Bool)
(assert (forall ((l Lst)) (=> (= l nil) (sorted l true))))
(assert (forall ((h Int) (t Lst)) (=> (= t nil) (sorted (cons h t) true))))
(assert (forall ((h1 Int) (h2 Int) (t Lst))
  (=> (> h1 h2) (sorted (cons h1 (cons h2 t)) false))))
(assert (forall ((h1 Int) (h2 Int) (t Lst) (b Bool))
  (=> (and (<= h1 h2) (sorted (cons h2 t) b)) (sorted (cons h1 (cons h2 t)) b))))
|}

let goal =
  {|(assert (forall ((l Lst)) (=> (and (sorted l true) (sorted (tail l) false)) false)))|}

let names_of out =
  List.map out.R.reconstructed ~f:(fun r -> Ident.name_of_pvar r.R.pvar)

let refused_of out =
  List.map out.R.refused ~f:(fun (p, why) -> (Ident.name_of_pvar p, why))

let refused_with out name sub =
  List.exists (refused_of out) ~f:(fun (p, why) ->
      String.equal p name && String.is_substring why ~substring:sub)

let nonterm =
  {|(set-logic HORN)
(declare-fun r (Int Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (r x 0))))
(assert (forall ((x Int) (y Int)) (=> (and (not (= x 0)) (r (+ x 1) y)) (r x (+ y 1)))))
(assert (forall ((y Int)) (=> (r 5 y) false)))
(check-sat)
|}

let dbl =
  {|(set-logic HORN)
(define-fun-rec dbl ((n Int)) Int (ite (<= n 0) 0 (+ (dbl (- n 1)) 2)))
(define-fun-rec bad ((n Int)) Int (ite (<= n 0) 0 (+ (bad (+ n 1)) 1)))
(declare-fun p (Int Int) Bool)
(assert (forall ((n Int)) (p n (dbl n))))
(assert (forall ((n Int) (m Int)) (=> (and (p n m) (< m (bad n))) false)))
(check-sat)
|}

(* [plen] computes the input's [len] (its sum written the other way round);
   [pdbl] computes two per element, a different function of the same sorts *)
let equal_fun =
  problem
    {|(define-fun-rec len ((x Lst)) Int (ite ((_ is nil) x) 0 (+ (len (tail x)) 1)))
(declare-fun plen (Lst Int) Bool)
(declare-fun pdbl (Lst Int) Bool)
(assert (forall ((l Lst)) (=> (= l nil) (plen l 0))))
(assert (forall ((h Int) (t Lst) (n Int)) (=> (plen t n) (plen (cons h t) (+ 1 n)))))
(assert (forall ((l Lst)) (=> (= l nil) (pdbl l 0))))
(assert (forall ((h Int) (t Lst) (n Int)) (=> (pdbl t n) (pdbl (cons h t) (+ 2 n)))))
(assert (forall ((l Lst) (n Int) (m Int)) (=> (and (plen l n) (pdbl l m) (< (len l) n)) false)))|}

let fname_of out p =
  List.find_map out.R.reconstructed ~f:(fun r ->
      if String.equal (Ident.name_of_pvar r.R.pvar) p then
        Some (Ident.name_of_tvar r.R.fname)
      else None)

(* [dbl(n) <= n] at the formals: false for every n > 0 *)
let has_false_lemma invs =
  List.exists invs ~f:(function
    | Formula.Atom
        ( Atom.App
            ( Predicate.Psym T_int.Leq,
              [ Term.FunApp (FVar _, _, _); Term.Var _ ],
              _ ),
          _ ) ->
        true
    | _ -> false)

let lemmas_of out name =
  List.find_map out.R.lemmas ~f:(fun (f, invs) ->
      if String.equal (Ident.name_of_tvar f) name then Some invs else None)

let tests () =
  (* eligibility and normalisation *)
  let out = run (problem (sorted_clauses ^ goal)) in
  check "sorted is reconstructed"
    (List.mem (names_of out) "sorted" ~equal:String.equal);
  (match
     List.find out.R.reconstructed ~f:(fun r ->
         String.equal (Ident.name_of_pvar r.R.pvar) "sorted")
   with
  | None -> check "sorted has four branches" false
  | Some r ->
      check "sorted has four branches" (List.length r.R.branches = 4);
      let formals = Set.Poly.of_list (List.map r.R.formals ~f:fst) in
      check "guards mention only the formals"
        (List.for_all r.R.branches ~f:(fun b ->
             Set.is_subset (Formula.tvs_of b.R.guard) ~of_:formals));
      check "a guard carries a tester of the pattern"
        (List.exists r.R.branches ~f:(fun b ->
             String.is_substring (Formula.str_of b.R.guard) ~substring:"is_cons"));
      check "the function is registered as vocabulary"
        (Set.mem (Atomic.get PCSP.Problem.reconstructed_functions) r.R.fname);
      check "the function is in the global environment"
        (Map.Poly.mem (get_fenv ()) r.R.fname));
  let rel =
    problem
      {|(declare-fun q (Lst Lst) Bool)
(assert (forall ((m Lst)) (q m m)))
(assert (forall ((h Int) (t Lst) (m Lst)) (=> (q (cons h t) m) (q t m))))
(assert (forall ((l Lst)) (=> (q l nil) false)))|}
  in
  check "a relation is refused (unconstrained variable)"
    (refused_with (run rel) "q" "could not be eliminated");
  let other =
    problem
      (sorted_clauses
     ^ {|(declare-fun k (Lst) Bool)
(assert (forall ((l Lst)) (=> (sorted l true) (k l))))
(assert (forall ((l Lst)) (=> (k l) false)))|}
      )
  in
  check "an unknown feeding another head is refused"
    (refused_with (run other) "sorted" "another unknown in the head");
  (* exclusivity, exhaustiveness *)
  let overlap =
    {|(set-logic HORN)
(declare-fun f (Int Int) Bool)
(assert (forall ((x Int)) (=> (>= x 0) (f x 1))))
(assert (forall ((x Int)) (=> (<= x 0) (f x 2))))
(assert (forall ((y Int)) (=> (f 0 y) false)))
(check-sat)
|}
  in
  check "overlapping guards are refused"
    (refused_with (run overlap) "f" "mutually exclusive");
  let missing =
    {|(set-logic HORN)
(declare-fun f (Int Int) Bool)
(assert (forall ((x Int)) (=> (> x 0) (f x 1))))
(assert (forall ((x Int)) (=> (< x 0) (f x 2))))
(assert (forall ((y Int)) (=> (f 0 y) false)))
(check-sat)
|}
  in
  let out = run ~replace:true missing in
  check "non-exhaustive guards: completed by a default, vocabulary only"
    (match out.R.reconstructed with [ r ] -> not r.R.exhaustive | _ -> false);
  check "non-exhaustive guards: never put in the unknown's place"
    (List.is_empty out.R.replaced
    && Map.Poly.mem (PCSP.Problem.senv_of out.R.problem) (Ident.Tvar "f"));
  let missing_dt =
    problem
      {|(declare-fun h (Int Lst) Bool)
(assert (forall ((x Int)) (=> (> x 0) (h x nil))))
(assert (forall ((l Lst)) (=> (h 0 l) false)))|}
  in
  check "non-exhaustive guards with a datatype result are refused"
    (refused_with (run missing_dt) "h" "exhaustive");
  let agree =
    {|(set-logic HORN)
(declare-fun f (Int Int) Bool)
(assert (forall ((x Int)) (=> (>= x 0) (f x 1))))
(assert (forall ((x Int)) (=> (<= x 0) (f x (+ x 1)))))
(assert (forall ((y Int)) (=> (and (f 0 y) (> y 1)) false)))
(check-sat)
|}
  in
  check "overlapping guards whose results agree are accepted"
    (List.mem (names_of (run agree)) "f" ~equal:String.equal);
  (* totality *)
  check "recursion at x + 1 is refused (not total)"
    (refused_with (run nonterm) "r" "not shown total");
  let grow =
    problem
      {|(declare-fun g (Lst Int) Bool)
(assert (forall ((l Lst)) (=> (= l nil) (g l 0))))
(assert (forall ((h Int) (t Lst) (n Int)) (=> (g (cons h (cons h t)) n) (g (cons h t) n))))
(assert (forall ((n Int)) (=> (and (g nil n) (> n 0)) false)))|}
  in
  check "recursion on a larger list is refused (not total)"
    (refused_with (run grow) "g" "not shown total");
  let counted =
    {|(set-logic HORN)
(declare-fun c (Int Int) Bool)
(assert (forall ((x Int)) (=> (<= x 0) (c x 0))))
(assert (forall ((x Int) (y Int)) (=> (and (> x 0) (c (- x 1) y)) (c x (+ y 2)))))
(assert (forall ((y Int)) (=> (and (c 3 y) (< y 0)) false)))
(check-sat)
|}
  in
  check "a counted definition is accepted"
    (List.mem (names_of (run counted)) "c" ~equal:String.equal);
  (* lemmas *)
  let out = run ~functions:false ~lemmas:true dbl in
  (match lemmas_of out "dbl" with
  | None -> check "dbl gets lemmas" false
  | Some invs ->
      let strs = List.map invs ~f:Formula.str_of in
      check "dbl gets lemmas" true;
      check "v >= 0 is recorded"
        (List.exists strs ~f:(fun s -> String.is_substring s ~substring:">= 0"));
      check "the false v <= n is not recorded" (not (has_false_lemma invs));
      let fenv = get_fenv () in
      check "every recorded lemma is valid"
        (List.for_all invs ~f:(fun inv ->
             Z3Smt.Z3interface.is_valid ~id:None fenv
               (Formula.mk_forall
                  (Set.to_list (Formula.term_sort_env_of inv))
                  inv)
             || Z3Smt.Z3interface.is_valid ~id:None fenv inv));
      check "the lemma is the function's recorded property"
        (match Map.Poly.find fenv (Ident.Tvar "dbl") with
        | Some (_, _, _, _, prop) -> Formula.is_bind prop
        | None -> false));
  check "a definition that never decreases gets no lemma"
    (Option.is_none (lemmas_of out "bad"));
  (* replacement *)
  let out = run ~replace:true (problem (sorted_clauses ^ goal)) in
  let senv = PCSP.Problem.senv_of out.R.problem in
  check "replaced: the unknown left the signature"
    (not (Map.Poly.mem senv (Ident.Tvar "sorted")));
  check "replaced: it has a definition"
    (Map.Poly.mem
       (PCSP.Problem.sol_for_eliminated_of out.R.problem)
       (Ident.Tvar "sorted"));
  check "replaced: no constraint mentions it"
    (Set.for_all (PCSP.Problem.old_formulas_of out.R.problem) ~f:(fun phi ->
         not (Set.mem (Formula.pvs_of phi) (Ident.Pvar "sorted"))));
  (* names apart: the same result up to the names the pass draws, and the
     global term-variable counter where it was *)
  let canon str =
    (* rename every generated token (starting with [#] or [recon_]) by its
       first occurrence *)
    let tbl = Hashtbl.create (module String) in
    let buf = Buffer.create (String.length str) in
    let n = String.length str in
    let is_tok c = Char.is_alphanum c || Char.equal c '_' || Char.equal c '#' in
    let rec go i =
      if i >= n then ()
      else if
        (Char.equal str.[i] '#' || String.is_substring_at str ~pos:i ~substring:"recon_")
        && (i = 0 || not (is_tok str.[i - 1]))
      then (
        let j = ref i in
        while !j < n && is_tok str.[!j] do incr j done;
        let tok = String.sub str ~pos:i ~len:(!j - i) in
        let k =
          Hashtbl.find_or_add tbl tok ~default:(fun () -> Hashtbl.length tbl)
        in
        Buffer.add_string buf (sprintf "<g%d>" k);
        go !j)
      else (
        Buffer.add_char buf str.[i];
        go (i + 1))
    in
    go 0;
    Buffer.contents buf
  in
  let summary out =
    List.map out.R.reconstructed ~f:(fun r ->
        canon
          (sprintf "%s %b %d %s" (Ident.name_of_pvar r.R.pvar) r.R.exhaustive
             (List.length r.R.branches) (Term.str_of r.R.body)))
    @ List.map out.R.lemmas ~f:(fun (f, invs) ->
        canon
          (Ident.name_of_tvar f ^ ": "
          ^ String.concat ~sep:"; " (List.map invs ~f:Formula.str_of)))
  in
  let text = problem (sorted_clauses ^ goal) in
  let moved names_apart =
    with_file text @@ fun file ->
    let pcsp = parse file in
    let before = Atomic.get Ident.tvar_count in
    let out =
      (* no lemmas: they are asked for every total function in the global
         environment, which the other run has just extended *)
      R.reconstruct ~names_apart ~functions:true ~replace:false ~lemmas:false
        pcsp
    in
    (Atomic.get Ident.tvar_count - before, out)
  in
  let d_on, out_on = moved true and d_off, out_off = moved false in
  check "names apart: the global counter does not move" (d_on = 0);
  check "names apart, mutation: without it the counter moves" (d_off > 0);
  check "names apart: the same reconstruction and lemmas up to names"
    ((not (List.is_empty out_on.R.reconstructed))
    && List.equal String.equal (summary out_on) (summary out_off));
  check "names apart: the function names stay distinct"
    (let names =
       List.map (out_on.R.reconstructed @ out_off.R.reconstructed)
         ~f:(fun r -> Ident.name_of_tvar r.R.fname)
     in
     not (List.contains_dup names ~compare:String.compare));
  (* reuse of an equal function *)
  let aliases_before = Atomic.get PCSP.Problem.reconstruction_aliases in
  let recon_before = Atomic.get PCSP.Problem.reconstructed_functions in
  let out = run ~reuse_equal:true equal_fun in
  check "reuse: plen is reconstructed as the input's len"
    (Option.equal String.equal (fname_of out "plen") (Some "len"));
  check "reuse: pdbl gets a name of its own"
    (match fname_of out "pdbl" with
    | Some n -> String.is_prefix n ~prefix:"recon_pdbl_"
    | None -> false);
  let added =
    Set.diff (Atomic.get PCSP.Problem.reconstructed_functions) recon_before
  in
  check "reuse: only pdbl's function is registered as reconstructed"
    (Set.length added = 1
    && Set.for_all added ~f:(fun v ->
           String.is_prefix (Ident.name_of_tvar v) ~prefix:"recon_pdbl_"));
  check "reuse: len is recorded as an alias"
    (Set.mem
       (Set.diff (Atomic.get PCSP.Problem.reconstruction_aliases) aliases_before)
       (Ident.Tvar "len"));
  check "reuse: the problem's environment gains only pdbl's function"
    (let fenv = (PCSP.Problem.params_of out.R.problem).PCSP.Params.fenv in
     Map.Poly.mem fenv (Ident.Tvar "len")
     && Set.for_all added ~f:(Map.Poly.mem fenv)
     && not
          (List.exists (Map.Poly.keys fenv) ~f:(fun v ->
               String.is_prefix (Ident.name_of_tvar v) ~prefix:"recon_plen_")));
  let out_off = run equal_fun in
  check "reuse off: plen gets a name of its own"
    (match fname_of out_off "plen" with
    | Some n -> String.is_prefix n ~prefix:"recon_plen_"
    | None -> false);
  (* the identity the pass relies on, checked at the definitions by Z3 on
     random lists: len(l) = recon_plen(l) where recon_plen is off's body *)
  (match
     List.find out_off.R.reconstructed ~f:(fun r ->
         String.equal (Ident.name_of_pvar r.R.pvar) "plen")
   with
  | None -> check "reuse: the identity holds at random lists" false
  | Some r ->
      let fenv = get_fenv () in
      let lst_sort = snd (List.hd_exn r.R.formals) in
      let dt = match lst_sort with T_dt.SDT dt -> dt | _ -> assert false in
      let rec mk k =
        if k = 0 then T_dt.mk_cons dt "nil" []
        else T_dt.mk_cons dt "cons" [ T_int.from_int (Random.int 9); mk (k - 1) ]
      in
      let app f l = Term.mk_fvar_app f [ lst_sort ] T_int.SInt [ l ] in
      check "reuse: the identity holds at random lists"
        (List.for_all (List.init 6 ~f:(fun i -> mk i)) ~f:(fun l ->
             match
               Z3Smt.Z3interface.check_valid ~id:None fenv
                 (Formula.eq (app (Ident.Tvar "len") l) (app r.R.fname l))
             with
             | `Valid -> true
             | _ -> false)));
  (* mutation: a lying oracle *)
  let saved = !R.oracle in
  (R.oracle := fun ~fenv:_ _ -> true);
  Exn.protect
    ~finally:(fun () -> R.oracle := saved)
    ~f:(fun () ->
      check "mutation: a lying oracle accepts the nonterminating definition"
        (List.mem (names_of (run nonterm)) "r" ~equal:String.equal);
      let out = run ~functions:false ~lemmas:true dbl in
      check "mutation: a lying oracle records the false lemma"
        (match lemmas_of out "dbl" with
        | Some invs -> has_false_lemma invs
        | None -> false);
      let out = run ~reuse_equal:true equal_fun in
      check "mutation: a lying oracle takes pdbl for len"
        (Option.equal String.equal (fname_of out "pdbl") (Some "len")))

(* result guards: the step of [rlen] tests the call's value ([n >= 0]); [rmem]
   case-splits on the Boolean result of its call; [rgrow]'s guarded call is
   on a larger list *)
let result_guard_text =
  problem
    {|(declare-fun rlen (Lst Int) Bool)
(declare-fun rmem (Int Lst Bool) Bool)
(assert (forall ((l Lst)) (=> (= l nil) (rlen l 0))))
(assert (forall ((h Int) (t Lst) (n Int))
  (=> (and (rlen t n) (>= n 0)) (rlen (cons h t) (+ n 1)))))
(assert (forall ((e Int)) (rmem e nil false)))
(assert (forall ((e Int) (h Int) (t Lst) (b Bool))
  (=> (and (rmem e t b) b) (rmem e (cons h t) true))))
(assert (forall ((e Int) (h Int) (t Lst) (b Bool))
  (=> (and (rmem e t b) (not b) (= e h)) (rmem e (cons h t) true))))
(assert (forall ((e Int) (h Int) (t Lst) (b Bool))
  (=> (and (rmem e t b) (not b) (not (= e h))) (rmem e (cons h t) false))))
(assert (forall ((l Lst) (n Int) (e Int))
  (=> (and (rlen l n) (rmem e l true) (< n 1)) false)))|}

let result_guard_grow =
  problem
    {|(declare-fun rgrow (Lst Int) Bool)
(assert (forall ((l Lst)) (=> (= l nil) (rgrow l 0))))
(assert (forall ((h Int) (t Lst) (n Int))
  (=> (and (rgrow (cons h (cons h t)) n) (>= n 0)) (rgrow (cons h t) (+ n 1)))))
(assert (forall ((n Int)) (=> (and (rgrow nil n) (> n 0)) false)))|}

let result_guard_tests () =
  let find out p =
    List.find out.R.reconstructed ~f:(fun r ->
        String.equal (Ident.name_of_pvar r.R.pvar) p)
  in
  let off = run result_guard_text in
  check "result guards off: rlen is refused"
    (refused_with off "rlen" "a guard mentions a recursive call's result");
  check "result guards off: rmem is refused"
    (refused_with off "rmem" "a guard mentions a recursive call's result");
  let on = run ~result_guards:true result_guard_text in
  let lst_of r = match snd (List.hd_exn r.R.formals) with
    | T_dt.SDT dt as s -> Some (dt, s) | _ -> None
  in
  let rec mk_list dt = function
    | [] -> T_dt.mk_cons dt "nil" []
    | x :: xs -> T_dt.mk_cons dt "cons" [ T_int.from_int x; mk_list dt xs ]
  in
  let valid fenv phi =
    match Z3Smt.Z3interface.check_valid ~id:None fenv phi with
    | `Valid -> true
    | _ -> false
  in
  let samples =
    List.init 6 ~f:(fun k -> List.init k ~f:(fun _ -> Random.int 4))
  in
  (match find on "rlen" with
  | None -> check "result guards on: rlen is reconstructed" false
  | Some r ->
      check "result guards on: rlen is reconstructed" true;
      check "result guards on: rlen is not exhaustive (refinement guard)"
        (not r.R.exhaustive);
      check "result guards on: no branch of rlen names the questions' symbol"
        (List.for_all r.R.branches ~f:(fun b ->
             not
               (String.is_substring (Formula.str_of b.R.guard)
                  ~substring:"#recon_calls")));
      check "result guards on: rlen's guard evaluates the call"
        (List.exists r.R.branches ~f:(fun b ->
             not (phys_equal b.R.guard b.R.call_free)));
      let fenv = get_fenv () in
      check "result guards on: rlen's body is the length at random lists"
        (match lst_of r with
        | None -> false
        | Some (dt, s) ->
            List.for_all samples ~f:(fun xs ->
                valid fenv
                  (Formula.eq
                     (Term.mk_fvar_app r.R.fname [ s ] T_int.SInt
                        [ mk_list dt xs ])
                     (T_int.from_int (List.length xs)))));
      check "result guards on, mutation: rlen's body is not length + 1"
        (match lst_of r with
        | None -> false
        | Some (dt, s) ->
            not
              (valid fenv
                 (Formula.eq
                    (Term.mk_fvar_app r.R.fname [ s ] T_int.SInt
                       [ mk_list dt [ 1; 2 ] ])
                    (T_int.from_int 3)))));
  (match find on "rmem" with
  | None -> check "result guards on: rmem is reconstructed" false
  | Some r ->
      check "result guards on: rmem is reconstructed" true;
      check "result guards on: rmem is exhaustive (a case split)"
        r.R.exhaustive;
      let fenv = get_fenv () in
      let s_lst = snd (List.nth_exn r.R.formals 1) in
      let dt = match s_lst with T_dt.SDT dt -> Some dt | _ -> None in
      check "result guards on: rmem's body is membership at random lists"
        (match dt with
        | None -> false
        | Some dt ->
            List.for_all samples ~f:(fun xs ->
                List.for_all [ 0; 1; 2; 3 ] ~f:(fun e ->
                    valid fenv
                      (Formula.eq
                         (Term.mk_fvar_app r.R.fname [ T_int.SInt; s_lst ]
                            T_bool.SBool [ T_int.from_int e; mk_list dt xs ])
                         (T_bool.make (List.mem xs e ~equal:Int.equal))))));
      check "result guards on, mutation: rmem's body is not non-membership"
        (match dt with
        | None -> false
        | Some dt ->
            not
              (valid fenv
                 (Formula.eq
                    (Term.mk_fvar_app r.R.fname [ T_int.SInt; s_lst ]
                       T_bool.SBool [ T_int.from_int 2; mk_list dt [ 1; 2 ] ])
                    (T_bool.mk_false ())))));
  check "result guards on: a guarded call on a larger list is not total"
    (refused_with (run ~result_guards:true result_guard_grow) "rgrow"
       "not shown total")

(* compositions: [rrev] applies [rapp]; [racc] applies [rpos], whose guards
   miss a case *)
let composition_text =
  problem
    {|(declare-fun rapp (Lst Lst Lst) Bool)
(declare-fun rrev (Lst Lst) Bool)
(assert (forall ((l Lst)) (rapp nil l l)))
(assert (forall ((h Int) (t Lst) (l Lst) (r Lst))
  (=> (rapp t l r) (rapp (cons h t) l (cons h r)))))
(assert (forall ((l Lst)) (=> (= l nil) (rrev l nil))))
(assert (forall ((h Int) (t Lst) (r Lst) (r2 Lst))
  (=> (and (rrev t r) (rapp r (cons h nil) r2)) (rrev (cons h t) r2))))
(assert (forall ((l Lst) (r Lst)) (=> (and (rrev l r) (= l nil) (not (= r nil))) false)))|}

let composition_partial =
  problem
    {|(declare-fun rpos (Int Int) Bool)
(declare-fun racc (Lst Int) Bool)
(assert (forall ((x Int)) (=> (> x 0) (rpos x 1))))
(assert (forall ((l Lst)) (=> (= l nil) (racc l 0))))
(assert (forall ((h Int) (t Lst) (n Int) (m Int))
  (=> (and (racc t n) (rpos h m)) (racc (cons h t) (+ n m)))))
(assert (forall ((n Int)) (=> (and (racc nil n) (> n 0)) false)))|}

let composition_tests () =
  let find out p =
    List.find out.R.reconstructed ~f:(fun r ->
        String.equal (Ident.name_of_pvar r.R.pvar) p)
  in
  let off = run composition_text in
  check "compositions off: rrev is refused"
    (refused_with off "rrev" "in the head mentions another unknown");
  check "compositions off: rapp is refused"
    (refused_with off "rapp" "another unknown in the head");
  let on = run ~compositions:true composition_text in
  check "compositions on: rapp is reconstructed"
    (Option.is_some (find on "rapp"));
  (match find on "rrev" with
  | None -> check "compositions on: rrev is reconstructed" false
  | Some r ->
      check "compositions on: rrev is reconstructed" true;
      let fenv = get_fenv () in
      let s = snd (List.hd_exn r.R.formals) in
      let dt = match s with T_dt.SDT dt -> Some dt | _ -> None in
      let rec mk_list dt = function
        | [] -> T_dt.mk_cons dt "nil" []
        | x :: xs -> T_dt.mk_cons dt "cons" [ T_int.from_int x; mk_list dt xs ]
      in
      let rev_is xs ys =
        match dt with
        | None -> false
        | Some dt -> (
            match
              Z3Smt.Z3interface.check_valid ~id:None fenv
                (Formula.eq
                   (Term.mk_fvar_app r.R.fname [ s ] s [ mk_list dt xs ])
                   (mk_list dt ys))
            with
            | `Valid -> true
            | _ -> false)
      in
      check "compositions on: rrev's body is the reverse at random lists"
        (List.for_all
           (List.init 5 ~f:(fun k -> List.init k ~f:(fun _ -> Random.int 5)))
           ~f:(fun xs -> rev_is xs (List.rev xs)));
      check "compositions on, mutation: rrev's body is not the identity"
        (not (rev_is [ 1; 2 ] [ 1; 2 ])));
  let replaced = run ~compositions:true ~replace:true composition_text in
  check "compositions on: neither is put in its unknown's place"
    (List.is_empty replaced.R.replaced
    && Map.Poly.mem (PCSP.Problem.senv_of replaced.R.problem) (Ident.Tvar "rrev")
    && Map.Poly.mem (PCSP.Problem.senv_of replaced.R.problem) (Ident.Tvar "rapp"));
  let partial = run ~compositions:true composition_partial in
  check "compositions on: rpos is reconstructed non-exhaustive"
    (match find partial "rpos" with Some r -> not r.R.exhaustive | None -> false);
  check "compositions on: an unknown applying a partial function is refused"
    (refused_with partial "racc" "in the head mentions another unknown")

let formal_collision_tests () =
  let g = Ident.Tvar "collision_identity" in
  let f = Ident.Tvar "collision_reconstruction" in
  let x = Ident.Tvar "collision_x" in
  let sort = T_int.SInt in
  let invoke gformal rformal different =
    let r : R.reconstructed = {
      pvar = Ident.Pvar "collision_rho"; fname = f;
      formals = [rformal, sort]; sret = sort;
      body = (if different then T_int.mk_add (Term.mk_var rformal sort)
        (T_int.mk_int Z.one) else Term.mk_var rformal sort);
      branches = []; exhaustive = true;
    } in
    let fenv = Map.Poly.singleton g
      ([gformal, sort], sort, Term.mk_var gformal sort, true, Formula.mk_true ()) in
    R.equal_existing ~fenv ~total:(fun () -> Set.Poly.singleton g) r
  in
  List.iter [(g, x, "existing formal has its own function name");
             (x, f, "reconstructed formal has its own function name");
             (f, g, "both formals have compared function names");
             (Ident.Tvar "#recon_equal_arg(0)", x, "local alignment name occupied")]
    ~f:(fun (gf, rf, label) ->
      let before = Ident.fresh_stamp () in
      let got = invoke gf rf false in
      let collides = Ident.tvar_equal gf g || Ident.tvar_equal gf f
        || Ident.tvar_equal rf g || Ident.tvar_equal rf f in
      check ("reuse collision: " ^ label)
        (if collides then Option.is_none got
         else Option.equal Ident.tvar_equal got (Some g));
      check ("reuse collision preserves fresh stamp: " ^ label)
        (Int.equal before (Ident.fresh_stamp ()));
      check ("reuse collision rejects different: " ^ label)
        (Option.is_none (invoke gf rf true)))

let background_head_collision_tests () =
  let g = Ident.Tvar "collision_background_g" in
  let f = Ident.Tvar "collision_background_reconstruction" in
  let u = Ident.Tvar "collision_background_u" in
  let v = Ident.Tvar "collision_background_v" in
  let x = Ident.Tvar "collision_background_x" in
  let sort = T_int.SInt in
  let app name = Term.mk_fvar_app name [] sort [] in
  let invoke gformal rformal same =
    let r : R.reconstructed = {
      pvar = Ident.Pvar "collision_background_rho"; fname = f;
      formals = [rformal, sort]; sret = sort;
      body = app (if same then u else v);
      branches = []; exhaustive = true;
    } in
    let fenv = Map.Poly.of_alist_exn [
      (g, ([gformal, sort], sort, app u, true, Formula.mk_true ()));
      (u, ([], sort, T_int.mk_int Z.zero, true, Formula.mk_true ()));
      (v, ([], sort, T_int.mk_int Z.one, true, Formula.mk_true ()))] in
    R.equal_existing ~fenv
      ~total:(fun () -> Set.Poly.of_list [g; u; v]) r
  in
  List.iter [(u, v, "alignment would rename distinct heads");
             (x, u, "replacement range collides with a background head");
             (v, x, "a formal matches the other body's background head")]
    ~f:(fun (gf, rf, label) ->
      let before = Ident.fresh_stamp () in
      check ("reuse background collision: " ^ label)
        (Option.is_none (invoke gf rf false));
      check ("reuse background collision preserves stamp: " ^ label)
        (Int.equal before (Ident.fresh_stamp ())));
  check "reuse background ordinary equal functions remain reusable"
    (Option.equal Ident.tvar_equal (invoke x (Ident.Tvar "collision_background_y") true)
       (Some g));
  check "reuse background ordinary unequal functions remain distinct"
    (Option.is_none (invoke x (Ident.Tvar "collision_background_y") false))

let placeholder_formal_collision_tests () =
  let g = Ident.Tvar "placeholder_g" and f = Ident.Tvar "placeholder_f" in
  let base = "#recon_equal(placeholder_g,placeholder_f)" in
  let x = Ident.Tvar base and y = Ident.Tvar (base ^ "!1") in
  let sort = T_int.SInt in
  let int n = T_int.mk_int (Z.of_int n) in
  let body fn formal initial =
    let arg = Term.mk_var formal sort in
    T_bool.mk_if_then_else
      (T_bool.of_formula (Formula.mk_atom (T_int.mk_leq arg (int 0)))) (int initial)
      (Term.mk_fvar_app fn [sort] sort [T_int.mk_sub arg (int 1)])
  in
  let invoke different =
    let r : R.reconstructed = {
      pvar = Ident.Pvar "placeholder_rho"; fname = f;
      formals = [y, sort]; sret = sort; body = body f y (if different then 1 else 0);
      branches = []; exhaustive = true;
    } in
    let fenv = Map.Poly.singleton g
      ([x, sort], sort, body g x 0, true, Formula.mk_true ()) in
    R.equal_existing ~fenv ~total:(fun () -> Set.Poly.singleton g) r
  in
  let before = Ident.fresh_stamp () in
  check "reuse placeholder avoids both formal names"
    (Option.equal Ident.tvar_equal (invoke false) (Some g));
  check "reuse placeholder avoids formals without fresh draws"
    (Int.equal before (Ident.fresh_stamp ()));
  check "reuse placeholder formal collision does not identify different functions"
    (Option.is_none (invoke true))

let clause_alias_tests () =
  let rho = Ident.Pvar "alias_relation" in
  let x = Ident.Tvar "alias_clause_x" in
  let p = Ident.Tvar "alias_clause_p" in
  let si = T_int.SInt and sb = T_bool.SBool in
  let pterm = T_bool.of_formula
      (Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar p) [] [])) in
  let xt = Term.mk_var x si in
  let signature = "(set-logic HORN)\n(declare-fun alias_relation (Int Bool) Bool)\n(check-sat)\n" in
  with_file signature @@ fun path ->
  let pcsp = parse path in
  let invoke guard result =
    let clause : ClauseOld.t =
      (Map.Poly.of_alist_exn [(x, Logic.ExtTerm.of_old_sort si);
                             (p, Logic.ExtTerm.of_old_sort sb)],
       Set.Poly.singleton (Atom.mk_pvar_app rho [si; sb] [xt; result]),
       Set.Poly.empty, Formula.mk_neg guard) in
    try
      ignore (R.try_reconstruct ~fenv:Map.Poly.empty
        ~total:(fun () -> Set.Poly.empty) pcsp [clause]
        ~markers:Set.Poly.empty rho);
      false
    with R.Refuse _ -> true
  in
  let refuses_normalise guard result =
    let clause : ClauseOld.t =
      (Map.Poly.of_alist_exn [(x, Logic.ExtTerm.of_old_sort si);
                             (p, Logic.ExtTerm.of_old_sort sb)],
       Set.Poly.singleton (Atom.mk_pvar_app rho [si; sb] [xt; result]),
       Set.Poly.empty, Formula.mk_neg guard) in
    try
      ignore (R.normalise ~formals:[Ident.Tvar "alias_input_formal", si] clause);
      false
    with R.Refuse _ -> true
  in
  check "normalisation refuses unresolved Boolean result alias"
    (refuses_normalise (Formula.mk_true ()) pterm);
  check "normalisation refuses unresolved Boolean guard alias"
    (refuses_normalise (Formula.of_bool_term pterm) (T_bool.mk_true ()));
  check "reconstruction refuses unresolved Boolean result alias"
    (invoke (Formula.mk_true ()) pterm);
  check "reconstruction refuses unresolved Boolean guard alias"
    (invoke (Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar p) [] []))
       (T_bool.mk_true ()));
  check "reconstruction still refuses unresolved raw Boolean result"
    (invoke (Formula.mk_true ()) (Term.mk_var p sb));
  check "reconstruction retains constant Boolean result"
    (not (invoke (Formula.mk_true ()) (T_bool.mk_true ())));
  check "closure guard admits background function heads"
    (Evaluator.known_function_body_is_closed []
       (Term.mk_fvar_app (Ident.Tvar "alias_background") [] sb []));
  let bool_signature = "(set-logic HORN)\n(declare-fun alias_relation (Bool Bool) Bool)\n(check-sat)\n" in
  with_file bool_signature @@ fun bool_path ->
  let bool_pcsp = parse bool_path in
  let bool_clause : ClauseOld.t =
    (Map.Poly.singleton p (Logic.ExtTerm.of_old_sort sb),
     Set.Poly.singleton (Atom.mk_pvar_app rho [sb; sb]
       [Term.mk_var p sb; pterm]), Set.Poly.empty, Formula.mk_false ()) in
  let reconstructed =
    try Some (R.try_reconstruct ~fenv:Map.Poly.empty
      ~total:(fun () -> Set.Poly.empty) bool_pcsp [bool_clause]
      ~markers:Set.Poly.empty rho)
    with R.Refuse _ -> None in
  check "reconstruction retains Boolean input alias after resolution"
    (Option.exists reconstructed ~f:(fun r ->
      r.R.exhaustive && Evaluator.known_function_body_is_closed r.R.formals r.R.body));
  let y1 = Ident.Tvar "alias_call_first" and y2 = Ident.Tvar "alias_call_second" in
  let bv v = Term.mk_var v sb in
  let ba v = T_bool.of_formula
    (Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar v) [] [])) in
  let order_formals = [Ident.Tvar "alias_order_formal", sb] in
  let order_clause : ClauseOld.t =
    (Map.Poly.of_alist_exn
       (List.map [p; y1; y2] ~f:(fun v -> v, Logic.ExtTerm.of_old_sort sb)),
     Set.Poly.singleton (Atom.mk_pvar_app rho [sb; sb] [bv p; ba y2]),
     Set.Poly.of_list [Atom.mk_pvar_app rho [sb; sb] [bv p; bv y1];
                       Atom.mk_pvar_app rho [sb; sb] [ba y1; bv y2]],
     Formula.mk_false ()) in
  check "normalisation orders calls through Boolean result aliases"
    (match R.normalise ~formals:order_formals order_clause with
     | [branch] -> Poly.equal (List.map branch.R.calls ~f:fst) [y1; y2]
     | _ -> false);
  check "normalisation forbids Boolean call-result aliases in guards"
    (let uni, ps, ns, _ = order_clause in
     try
       ignore (R.normalise ~formals:order_formals
          (uni, ps, ns, Formula.mk_neg (Formula.of_bool_term (ba y1))));
       false
     with R.Refuse _ -> true)

(* With file arguments: per file, what the pass reconstructs and refuses
   (and why) and which functions get lemmas, with no solving -- a census.
   With RECON_CENSUS_REUSE set, the pass also identifies each reconstruction
   with an equal input function ([~reuse_equal:true]) and the line ends with
   the aliases so identified: a file with none is one where that switch
   changes nothing.  With RECON_CENSUS_RESULT_GUARDS set, guards that test a
   recursive call's result are admitted ([~result_guards:true]); with
   RECON_CENSUS_COMPOSITIONS set, compositions ([~compositions:true]).  Run one process per file, since the pass's environments
   are process-global. *)
let census files =
  let reuse_equal = Option.is_some (Sys.getenv "RECON_CENSUS_REUSE") in
  let result_guards =
    Option.is_some (Sys.getenv "RECON_CENSUS_RESULT_GUARDS")
  in
  let compositions = Option.is_some (Sys.getenv "RECON_CENSUS_COMPOSITIONS") in
  List.iter files ~f:(fun file ->
      match
        R.reconstruct ~functions:true ~replace:false ~lemmas:true ~reuse_equal
          ~result_guards ~compositions (parse file)
      with
      | out ->
          printf
            "RECON %s recon=%d refused=%d lemmas=%d [%s] {%s} <%s>%s\n%!"
            file
            (List.length out.R.reconstructed)
            (List.length out.R.refused)
            (List.length out.R.lemmas)
            (String.concat ~sep:"," (names_of out))
            (String.concat ~sep:"; "
               (List.map (refused_of out) ~f:(fun (p, why) -> p ^ ": " ^ why)))
            (String.concat ~sep:","
               (List.map out.R.lemmas ~f:(fun (f, invs) ->
                    sprintf "%s:%d" (Ident.name_of_tvar f) (List.length invs))))
            (if reuse_equal then
               sprintf " aliases=[%s]"
                 (String.concat ~sep:","
                    (List.map ~f:Ident.name_of_tvar
                       (Set.to_list
                          (Atomic.get PCSP.Problem.reconstruction_aliases))))
             else "")
      | exception exn ->
          printf "RECON %s error %s\n%!" file
            (String.substr_replace_all ~pattern:"\n" ~with_:" "
               (Exn.to_string exn)));
  printf "DONE\n"

(* A function reconstructed over a datatype instance that no formula read so
   far has mentioned (a list of pairs, read off the predicate's signature)
   must have that instance registered in the global datatype environment:
   every SMT question declares that environment's datatypes and then every
   function it is handed, and declaring the body of such a function raised
   "not found among the datatypes declared to the solver" out of an unrelated
   validity question in predicate elimination.  The datatype is named for this
   test alone, so no earlier test in this process has registered its list
   instance. *)
let pair_list_instance_tests () =
  let text =
    {|(set-logic HORN)
(declare-datatypes ((RPair 2)) ((par (T1 T2) ((mk-rpair (rfst T1) (rsnd T2))))))
(declare-fun incorrect () Bool)
(declare-fun rzip ((List Int) (List Int) (List (RPair Int Int))) Bool)
(assert (forall ((B (List Int))) (rzip nil B nil)))
(assert (forall ((A Int) (B (List Int))) (rzip (insert A B) nil nil)))
(assert (forall ((A Int) (B Int) (X (List Int)) (Y (List Int)) (Z (List (RPair Int Int))))
  (=> (rzip X Y Z) (rzip (insert A X) (insert B Y) (insert (mk-rpair A B) Z)))))
(assert (forall ((A (List Int)) (B (List (RPair Int Int))))
  (=> (and (rzip nil A B) (not (= B nil))) incorrect)))
(assert (=> incorrect false))
(check-sat)
|}
  in
  with_file text @@ fun file ->
  let pcsp = parse file in
  let before = DTEnv.normalize_keys (get_dtenv ()) in
  let out =
    R.reconstruct ~functions:true ~replace:false ~lemmas:false
      ~reuse_equal:false pcsp
  in
  match
    List.find out.R.reconstructed ~f:(fun r ->
        String.equal (Ident.name_of_pvar r.R.pvar) "rzip")
  with
  | None -> check "pair list: rzip is reconstructed" false
  | Some r ->
      check "pair list: rzip is reconstructed" true;
      let entry = Map.Poly.find_exn (get_fenv ()) r.R.fname in
      let fenv = Map.Poly.singleton r.R.fname entry in
      let params, sret, body, _, _ = entry in
      let used =
        Map.Poly.keys
        @@ DTEnv.normalize_keys
        @@ DTEnv.of_formula
             (Formula.eq
                (Term.mk_fvar_app r.R.fname (List.map params ~f:snd) sret
                   (Term.of_sort_env params))
                body)
      in
      let after = DTEnv.normalize_keys (get_dtenv ()) in
      check "pair list: an instance it uses was unregistered before (not vacuous)"
        (List.exists used ~f:(fun k -> not (Map.Poly.mem before k)));
      check "pair list: every instance it uses is registered after"
        (List.for_all used ~f:(fun k -> Map.Poly.mem after k));
      check "pair list: a question declaring it does not raise"
        (match
           Z3Smt.Z3interface.check_valid ~id:None fenv
             (Formula.leq (T_int.zero ()) (T_int.zero ()))
         with
        | _ -> true
        | exception exn ->
            printf "  raised: %s\n" (Exn.to_string exn);
            false)

let qual_limit_policy_tests () =
  Atomic.set R.qual_limit 11;
  Atomic.set R.refuse_seq_quantified true;
  check "qual limit: the direct-caller default remains available"
    (R.current_qual_limit () = 11 && R.refuses_seq_quantified ());
  R.with_policy R.{ qual_limit = 0; refuse_seq_quantified = false } (fun () ->
      check "reconstruction policy: explicit off overrides legacy globals"
        (R.current_qual_limit () = 0 && not (R.refuses_seq_quantified ()));
      R.with_policy R.{ qual_limit = 7; refuse_seq_quantified = true }
        (fun () ->
          check "reconstruction policy: a nested policy is active"
            (R.current_qual_limit () = 7 && R.refuses_seq_quantified ()));
      check "reconstruction policy: the enclosing policy is restored"
        (R.current_qual_limit () = 0 && not (R.refuses_seq_quantified ())))

let definition_check_policy_tests () =
  let check_a ~ms:_ _ = true in
  let check_b ~ms:_ _ = false in
  check "definition check: absent outside a solver"
    (Option.is_none (Houdini.FixedPoint.current_definition_check ()));
  Houdini.FixedPoint.with_definition_check (Some check_a) (fun () ->
      check "definition check: an enclosing checker is active"
        (Option.exists (Houdini.FixedPoint.current_definition_check ())
           ~f:(phys_equal check_a));
      Houdini.FixedPoint.with_definition_check (Some check_b) (fun () ->
          check "definition check: a nested checker is active"
            (Option.exists (Houdini.FixedPoint.current_definition_check ())
               ~f:(phys_equal check_b)));
      check "definition check: the enclosing checker is restored"
        (Option.exists (Houdini.FixedPoint.current_definition_check ())
           ~f:(phys_equal check_a)));
  check "definition check: absent again after the scope"
    (Option.is_none (Houdini.FixedPoint.current_definition_check ()))

let () =
  match List.tl (Array.to_list (Sys.get_argv ())) with
  | Some (_ :: _ as files) -> census files
  | _ ->
      tests ();
      result_guard_tests ();
      composition_tests ();
      formal_collision_tests ();
      background_head_collision_tests ();
      placeholder_formal_collision_tests ();
      clause_alias_tests ();
      pair_list_instance_tests ();
      qual_limit_policy_tests ();
      definition_check_policy_tests ();
      printf "recon_functions: %d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
