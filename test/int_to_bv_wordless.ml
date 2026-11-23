(* Does skipping the word rewrites of a question with no word change
   anything?

   [Z3interface.int_to_bv_range_subst] (and [int_to_bv_words_subst]) answer a
   question in which no [int_to_bv n t] of a known width occurs at once, with
   the question unchanged, instead of running the three rewrites
   ([set_int_to_bv_skip_wordless], on by default).  Checked here:
   (a) on every question the word test calls wordless -- random linear
       questions over integers and reals, with and without quantifiers, and
       the questions of a ranking search when INT_TO_BV_WORDLESS_DUMP=<file>
       names a COAR_DUMP_SIGN_CELLS dump -- the three rewrites, run in full
       with the twins switch off and on, return the question itself and pick
       nothing, and the generalising form returns [None];
   (b) on every question with a word the test says so, so the rewrites run;
   (c) [check_sat] with [set_int_to_bv_range] on answers every random
       question alike with the skip on and off;
   (d) two wrong word tests are caught: one that reads only the first formula
       of a question (the bounds of [x] in one formula, its word in another),
       and one that never finds a word;
   (e) the early-exit word search ([has_int_to_bv_word]) answers as the
       search that builds the set of words ([has_int_to_bv_word_by_set]) on
       every question above and on hand-made shapes that reach each place the
       search looks or must not look: a word inside an array [lambda] (not
       searched by either), inside a formula embedded in a term, in a [let]
       term's definition and body, in a [let]-formula's definition and body,
       and under a quantifier binding the word's variable.

   Build and run with
     dune build test/int_to_bv_wordless.exe && ./_build/default/test/int_to_bv_wordless.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let iv k = Term.mk_var (Ident.Tvar (sprintf "x%d" k)) T_int.SInt
let rv k = Term.mk_var (Ident.Tvar (sprintf "r%d" k)) T_real.SReal
let i n = T_int.mk_int (Z.of_int n)
let bv n t = T_irb.mk_int_to_bv ~size:(Some n) t
let ubv n t = T_irb.mk_bv_to_int ~size:(Some n) ~signed:(Some false) t

(* a random linear atom over [nv] integer variables, or real ones *)
let atom st ~real nv =
  let pick () = Random.State.int st nv in
  let c () = Random.State.int st 7 - 3 in
  if real then
    let t =
      T_real.mk_rsum (T_real.rzero ())
        (List.init 2 ~f:(fun _ ->
             T_real.mk_rmul (T_real.mk_real (Q.of_int (c ()))) (rv (pick ()))))
    in
    Formula.leq t (T_real.mk_real (Q.of_int (c ())))
  else
    let t =
      T_int.mk_add (T_int.mk_mul (i (c ())) (iv (pick ()))) (iv (pick ()))
    in
    match Random.State.int st 3 with
    | 0 -> Formula.leq t (i (c ()))
    | 1 -> Formula.eq t (i (c ()))
    | _ -> Formula.mk_atom (T_int.mk_geq t (i (c ())))

(* a random question: 1-3 formulas, each a conjunction or disjunction of
   atoms, sometimes under a quantifier; [word] puts [int_to_bv 8] of a
   variable or of a sum somewhere *)
let question st ~word =
  let real = Random.State.bool st in
  let nv = 2 + Random.State.int st 3 in
  let formula () =
    let atoms =
      List.init (1 + Random.State.int st 4) ~f:(fun _ -> atom st ~real nv)
    in
    let phi =
      if Random.State.bool st then Formula.and_of atoms else Formula.or_of atoms
    in
    if Random.State.int st 4 = 0 && not real then
      Formula.forall [ (Ident.Tvar "x0", T_int.SInt) ] phi
    else phi
  in
  let phis = List.init (1 + Random.State.int st 3) ~f:(fun _ -> formula ()) in
  if not word then phis
  else
    let arg =
      if Random.State.bool st then iv 1 else T_int.mk_add (iv 1) (i 1)
    in
    let w = Formula.eq (ubv 8 (bv 8 arg)) (i (Random.State.int st 5)) in
    let k = Random.State.int st (List.length phis) in
    List.mapi phis ~f:(fun j phi ->
        if j = k then Formula.and_of [ phi; w ] else phi)

let unchanged phis (phis', picked) =
  List.is_empty picked
  && List.length phis = List.length phis'
  && List.for_all2_exn phis phis' ~f:phys_equal

let part_ab qs =
  List.iteri qs ~f:(fun qi (phis, word) ->
      let has = Zi.has_int_to_bv_word phis in
      check
        (sprintf "(b) question %d: the word test finds the word" qi)
        (has || not word);
      if not has then (
        List.iter [ false; true ] ~f:(fun twins ->
            Zi.set_int_to_bv_twins twins;
            check
              (sprintf
                 "(a) question %d (twins %b): the rewrites leave it as it is" qi
                 twins)
              (unchanged phis (Zi.int_to_bv_range_subst_all phis)));
        Zi.set_int_to_bv_twins false;
        Zi.set_int_to_bv_skip_wordless false;
        check
          (sprintf "(a) question %d: the generalising form has nothing to say"
             qi)
          (Option.is_none (Zi.int_to_bv_words_subst phis));
        Zi.set_int_to_bv_skip_wordless true))

let answer phis =
  match Zi.check_sat ~timeout:(Some 2000) ~id:None (get_fenv ()) phis with
  | `Sat _ -> `Sat
  | `Unsat -> `Unsat
  | _ -> `Unknown

let part_c qs =
  Zi.set_int_to_bv_range true;
  List.iteri qs ~f:(fun qi (phis, _) ->
      Zi.set_int_to_bv_skip_wordless false;
      let off = answer phis in
      Zi.set_int_to_bv_skip_wordless true;
      let on = answer phis in
      match (off, on) with
      | `Unknown, _ | _, `Unknown -> ()
      | _ ->
          check (sprintf "(c) question %d: same answer" qi) (Poly.equal off on))

(* a wrong word test is caught when some question it calls wordless is
   rewritten by the full rewrites *)
let caught ~has_word qs =
  Zi.set_int_to_bv_twins false;
  List.exists qs ~f:(fun (phis, _) ->
      (not (has_word phis))
      && not (unchanged phis (Zi.int_to_bv_range_subst_all phis)))

let part_d qs =
  (* [0 <= x1 < 256] in the first formula, its word in the second: the
     bounded rewrite picks [x1] *)
  let split =
    [
      Formula.and_of
        [
          Formula.mk_atom (T_int.mk_geq (iv 1) (i 0));
          Formula.mk_atom (T_int.mk_lt (iv 1) (i 256));
        ];
      Formula.eq (ubv 8 (bv 8 (iv 1))) (i 3);
    ]
  in
  let qs = (split, true) :: qs in
  check "(d) the full rewrites pick the split question's word"
    (not (unchanged split (Zi.int_to_bv_range_subst_all split)));
  check "(d) a test reading only the first formula is caught"
    (caught ~has_word:(fun phis -> Zi.has_int_to_bv_word (List.take phis 1)) qs);
  check "(d) a test that never finds a word is caught"
    (caught ~has_word:(fun _ -> false) qs);
  check "(d) the real test is not caught"
    (not (caught ~has_word:Zi.has_int_to_bv_word qs))

let part_e qs =
  let w = Formula.eq (ubv 8 (bv 8 (iv 1))) (i 3) in
  let wt = bv 8 (iv 1) in
  let x = Ident.Tvar "x9" in
  let lam =
    T_array.mk_lambda (Ident.Tvar "x1", T_int.SInt) T_bool.SBool
      (T_bool.of_formula w)
  in
  let shapes =
    [
      [ Formula.eq lam lam ];
      [ Formula.eq (T_bool.of_formula w) (T_bool.mk_true ()) ];
      [ Formula.eq (Term.mk_let_term x T_int.SInt (ubv 8 wt) (iv 9)) (i 0) ];
      [ Formula.eq (Term.mk_let_term x T_int.SInt (i 0) (ubv 8 wt)) (i 0) ];
      [ Formula.mk_let_formula x T_int.SInt (ubv 8 wt) (Formula.mk_true ()) ];
      [ Formula.mk_let_formula x T_int.SInt (i 0) w ];
      [ Formula.forall [ (Ident.Tvar "x1", T_int.SInt) ] w ];
      [ Formula.exists [ (Ident.Tvar "x1", T_int.SInt) ] (Formula.mk_neg w) ];
      [ Formula.and_of [ Formula.mk_true (); Formula.or_of [ w; w ] ] ];
    ]
  in
  List.iteri
    (List.map qs ~f:fst @ shapes)
    ~f:(fun qi phis ->
      check
        (sprintf "(e) question %d: the early-exit search answers as the set" qi)
        (Bool.equal
           (Zi.has_int_to_bv_word phis)
           (Zi.has_int_to_bv_word_by_set phis)))

(* the questions of a ranking search's feasibility checks, as
   [sign_cell_ranking] writes them: rows [k . z <= b] over reals *)
let dumped () =
  match Sys.getenv "INT_TO_BV_WORDLESS_DUMP" with
  | None | Some "" -> []
  | Some file ->
      In_channel.read_lines file
      |> List.concat_map ~f:(fun line ->
          match String.lsplit2 line ~on:'|' with
          | None -> []
          | Some (_, body) ->
              String.split body ~on:';'
              |> List.map ~f:(fun r ->
                  String.split (String.strip r) ~on:' '
                  |> List.filter ~f:(fun s -> not (String.is_empty s))
                  |> List.map ~f:(fun row ->
                      let ks, b = String.rsplit2_exn row ~on:':' in
                      let ks =
                        List.map (String.split ks ~on:',') ~f:Z.of_string
                      in
                      Formula.leq
                        (T_real.mk_rsum (T_real.rzero ())
                           (List.mapi ks ~f:(fun j k ->
                                T_real.mk_rmul
                                  (T_real.mk_real (Q.of_bigint k))
                                  (rv j))))
                        (T_real.mk_real (Q.of_string b)))
                  |> fun rows -> ([ Formula.and_of rows ], false)))

let () =
  let st = Random.State.make [| 1025 |] in
  let qs =
    List.init 300 ~f:(fun k ->
        let word = k % 3 = 0 in
        (question st ~word, word))
  in
  let dump = dumped () in
  part_ab (qs @ dump);
  part_c (List.take qs 120);
  part_d qs;
  part_e (qs @ dump);
  printf
    "%d questions (%d from the dump); %d skipped by the test; %d ok, %d \
     violations\n"
    (List.length qs + List.length dump)
    (List.length dump)
    (Atomic.get Zi.int_to_bv_wordless_skips)
    !ok !bad;
  if !bad > 0 then exit 1
