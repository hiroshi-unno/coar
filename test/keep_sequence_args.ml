(* With [DimReducer.elim_pcsp_args ~keep_sequences:true] (the preprocessor's
 * [argument_reduction.reduce.keep_sequences], on by default), does argument reduction
 * keep every argument of sequence sort and otherwise erase no more than it
 * erases with the switch off?
 *
 * 1. A loop with a ghost history: [P(x, s)] with the fact [P(0, [])], the
 *    step [P(x, s) /\ x < 10 => P(x + 1, s ++ [x])] and the goal
 *    [P(x, s) => x >= 0].  The history is read by no constraint, so with the
 *    switch off it is erased; with it on it stays, and the counter, which the
 *    goal reads, stays both times.
 * 2. 600 random problems over [P(Int, Seq Int)] and [Q(Seq Int, Int)], whose
 *    clauses pass sequences on, extend them, compare their lengths with
 *    integers or leave them alone.  With the switch on no sequence position of
 *    either unknown is erased, and the erased positions are a subset of those
 *    erased with it off (keeping an argument can only keep the variables it
 *    mentions from being erased elsewhere).  Some problems must have a
 *    sequence position erased with the switch off, so the comparison is not
 *    vacuous.
 *
 *   dune build test/keep_sequence_args.exe && ./_build/default/test/keep_sequence_args.exe *)

open Core
open Ast
open Ast.LogicOld
module DR = Preprocessing.DimReducer.Make ((val Common.Debug.Config.disable))

let int_s = T_int.SInt
let seq_s = T_seq.SSeq int_s
let iv n = Term.mk_var (Ident.Tvar n) int_s
let sv n = Term.mk_var (Ident.Tvar n) seq_s
let num i = T_int.mk_int (Z.of_int i)
let p_sort = Sort.mk_arrow int_s (Sort.mk_arrow seq_s T_bool.SBool)
let q_sort = Sort.mk_arrow seq_s (Sort.mk_arrow int_s T_bool.SBool)

let exi_old =
  Map.Poly.of_alist_exn [ (Ident.Tvar "P", p_sort); (Ident.Tvar "Q", q_sort) ]

let exi_new = Logic.of_old_sort_env_map exi_old

let papp x s =
  Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "P") [ int_s; seq_s ] [ x; s ])

let qapp s y =
  Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "Q") [ seq_s; int_s ] [ s; y ])

let ints = [| "x"; "y"; "z" |]
let seqs = [| "s"; "t" |]
let pick a = a.(Random.int (Array.length a))

let senv_of phi =
  Map.Poly.of_alist_exn
  @@ List.filter_map
       (Array.to_list ints @ Array.to_list seqs)
       ~f:(fun x ->
         if Set.mem (Formula.tvs_of phi) (Ident.Tvar x) then
           Some
             ( Ident.Tvar x,
               if Array.mem seqs x ~equal:String.equal then seq_s else int_s )
         else None)

let reset_counters () =
  List.iter
    Ident.
      [
        tvar_count;
        dontcare_count;
        dummy_tvar_count;
        svar_count;
        evar_count;
        rvar_count;
        pvar_count;
        parameter_cout;
        head_arg_count;
      ]
    ~f:(fun c -> Atomic.set c 0)

(* the [kept-sequence-arg] count the last reduction added *)
let last_acts = ref 0

(* the erased positions of each unknown, by original position *)
let erased keep phis =
  reset_counters ();
  let pcsp =
    PCSP.Problem.of_old_formulas ~params:(PCSP.Params.make exi_new)
      (Set.Poly.of_list (List.map phis ~f:(fun phi -> (senv_of phi, phi))))
  in
  let param_logs = DR.init_param_logs_of (PCSP.Problem.senv_of pcsp) in
  Atomic.set Preprocessing.DimReducer.count_kept_sequence_acts true;
  let a0 = Atomic.get Preprocessing.DimReducer.kept_sequence_acts in
  let res = DR.elim_pcsp_args ~keep_sequences:keep param_logs pcsp in
  last_acts := Atomic.get Preprocessing.DimReducer.kept_sequence_acts - a0;
  fun p ->
    match Map.Poly.find (PCSP.Problem.erasure_trail_of res) (Ident.Pvar p) with
    | None -> Int.Set.empty
    | Some l -> Int.Set.of_list (List.concat_map l ~f:snd)

let seq_pos = function "P" -> 1 | _ -> 0
let failures = ref 0

let check name b =
  if not b then (
    incr failures;
    printf "FAIL %s\n" name)

let ghost () =
  let x = iv "x" and s = sv "s" in
  [
    Formula.mk_imply (Formula.mk_true ()) (papp (num 0) (T_seq.mk_empty int_s));
    Formula.mk_imply
      (Formula.mk_and (papp x s) (Formula.lt x (num 10)))
      (papp
         (T_int.mk_add x (num 1))
         (T_seq.mk_concat int_s s (T_seq.mk_unit int_s x)));
    Formula.mk_imply (papp x s) (Formula.geq x (num 0));
  ]

let ghost_sequence_erased keep =
  let phis = ghost () in
  let pcsp =
    PCSP.Problem.of_old_formulas ~params:(PCSP.Params.make exi_new)
      (Set.Poly.of_list (List.map phis ~f:(fun phi -> (senv_of phi, phi))))
  in
  let param_logs = DR.init_param_logs_of (PCSP.Problem.senv_of pcsp) in
  let res = DR.elim_pcsp_args ~keep_sequences:keep param_logs pcsp in
  match Map.Poly.find (PCSP.Problem.erasure_trail_of res) (Ident.Pvar "P") with
  | None -> false
  | Some l -> List.exists (List.concat_map l ~f:snd) ~f:(Int.equal 1)

let rand_int () =
  if Random.int 3 = 0 then num (Random.int 3) else iv (pick ints)

let rand_seq () =
  match Random.int 4 with
  | 0 -> T_seq.mk_empty int_s
  | 1 ->
      T_seq.mk_concat int_s (sv (pick seqs)) (T_seq.mk_unit int_s (rand_int ()))
  | _ -> sv (pick seqs)

let rand_atom () =
  if Random.bool () then papp (rand_int ()) (rand_seq ())
  else qapp (rand_seq ()) (rand_int ())

let rand_pure () =
  match Random.int 4 with
  | 0 -> Formula.geq (T_seq.mk_len int_s (sv (pick seqs))) (iv (pick ints))
  | 1 -> Formula.lt (iv (pick ints)) (num (Random.int 5))
  | 2 -> Formula.eq (iv (pick ints)) (iv (pick ints))
  | _ -> Formula.mk_true ()

let rand_clause () =
  let body =
    Formula.and_of
      (rand_pure () :: List.init (Random.int 3) ~f:(fun _ -> rand_atom ()))
  in
  let head = if Random.int 4 = 0 then rand_pure () else rand_atom () in
  Formula.mk_imply body head

let () =
  let g = ghost () in
  let off = erased false g and on = erased true g in
  check "ghost: off erases the history" (Set.mem (off "P") 1);
  check "ghost: on keeps the history" (not (Set.mem (on "P") 1));
  check "ghost: the counter stays"
    (not (Set.mem (off "P") 0 || Set.mem (on "P") 0));
  check "ghost: the act counted" (!last_acts = 1);
  let acted = ref 0 in
  Random.init 20261021;
  let total = 600 and vacuous = ref 0 in
  for i = 1 to total do
    let phis = List.init (2 + Random.int 4) ~f:(fun _ -> rand_clause ()) in
    let off = erased false phis in
    check
      (sprintf "problem %d: an act counted with the switch off" i)
      (!last_acts = 0);
    let on = erased true phis in
    let differ =
      List.exists [ "P"; "Q" ] ~f:(fun p -> not (Set.equal (off p) (on p)))
    in
    if differ then incr acted;
    (* the count is exact: one act exactly when the erased positions differ *)
    check
      (sprintf "problem %d: act counted %d, erasures %s" i !last_acts
         (if differ then "differ" else "agree"))
      (!last_acts = if differ then 1 else 0);
    List.iter [ "P"; "Q" ] ~f:(fun p ->
        if Set.mem (off p) (seq_pos p) then incr vacuous;
        check
          (sprintf
             "problem %d %s: a sequence position erased with the switch on" i p)
          (not (Set.mem (on p) (seq_pos p)));
        check
          (sprintf "problem %d %s: on erases a position off keeps" i p)
          (Set.is_subset (on p) ~of_:(off p)))
  done;
  let concurrent_rounds = 50 in
  let run keep expected =
    List.for_all (List.init concurrent_rounds ~f:Fn.id) ~f:(fun _ ->
        Bool.equal (ghost_sequence_erased keep) expected)
  in
  let kept = Domain.spawn (fun () -> run true false) in
  let erased = Domain.spawn (fun () -> run false true) in
  check "concurrent opposite policies stay call-local"
    (Domain.join kept && Domain.join erased);
  printf
    "%d problems, %d (unknown, problem) pairs with the sequence erased off, %d \
     acts counted, %d concurrent policy pairs, %d failures\n"
    total !vacuous !acted concurrent_rounds !failures;
  if !failures > 0 || !vacuous = 0 || !acted = total || !acted = 0 then (
    printf "FAILED\n";
    exit 1)
  else printf "OK\n"
