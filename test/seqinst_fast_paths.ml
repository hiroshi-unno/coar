(* Do the faster forms in the zero-unknown verdict's sequence instantiation
   give what the forms they replaced gave?  Each reference below is the
   earlier code, copied:
   - [select_offsets] against the filter-dedup-[List.mem]-take it replaced,
     on random offset lists (free of repetitions, as [dedup_terms] leaves
     them), random bound sets and random [existing] lists;
   - [PieceGroups.inter_entries], [minus_entries], [question_entries] and
     [size_of_entries] against [inter], [minus], [question] and the summed
     [Formula.ast_size] on the entries' formulas, and the fold of
     [inter_entries] from the first list against the fold of [inter] over all
     lists from the first (the common part the grouping keeps as it goes);
   - [PieceGroups.in_order] against the single-table form it replaced.
   Lists are compared structurally (and [inter_entries] must return entries
   of its first argument, physically).  Terms share long prefixes, so the
   ten-node default hash would collide.

   Build and run with
     dune build test/seqinst_fast_paths.exe && ./_build/default/test/seqinst_fast_paths.exe *)
open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation
module G = Inst.PieceGroups

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let se = T_int.SInt
let tv i = Ident.Tvar (sprintf "v%d" i)
let var i = Term.mk_var (tv i) (T_seq.SSeq se)
let ivar i = Term.mk_var (tv (10 + i)) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let rec chain d last =
  if d = 0 then last else T_seq.mk_concat se (var (d % 3)) (chain (d - 1) last)

let gen st =
  match Random.State.int st 5 with
  | 0 -> int (Random.State.int st 4)
  | 1 -> ivar (Random.State.int st 4)
  | 2 -> T_seq.mk_len se (chain (8 + Random.State.int st 4) (var (Random.State.int st 3)))
  | 3 -> T_int.mk_sub (ivar (Random.State.int st 4)) (T_seq.mk_len se (var (Random.State.int st 3)))
  | _ -> T_int.mk_add (ivar (Random.State.int st 4)) (int (Random.State.int st 3))

(* the earlier choice of offsets, copied from [instantiate_int] *)
let reference_offsets ~max ~bound ~existing offsets =
  let as_offset =
    List.filter offsets ~f:(fun t -> Set.is_empty (Set.inter (Term.tvs_of t) bound))
  in
  List.take
    (List.filter (Inst.dedup_terms as_offset) ~f:(fun t ->
         not (List.mem existing t ~equal:Stdlib.( = ))))
    max

let () =
  let st = Random.State.make [| 7 |] in
  let differ = ref 0 and nonempty = ref 0 and cut = ref 0 in
  for _ = 1 to 3000 do
    let offsets =
      Inst.dedup_terms (List.init (Random.State.int st 30) ~f:(fun _ -> gen st))
    in
    let existing =
      Inst.dedup_terms (List.init (Random.State.int st 10) ~f:(fun _ -> gen st))
    in
    let bound =
      Set.Poly.of_list
        (List.filter (List.init 7 ~f:(fun i -> tv (if i < 3 then i else 7 + i)))
           ~f:(fun _ -> Random.State.int st 3 = 0))
    in
    let max = Random.State.int st 10 in
    let a = reference_offsets ~max ~bound ~existing offsets in
    let b =
      Inst.select_offsets ~max ~bound ~existing
        (List.map offsets ~f:(fun t -> (t, lazy (Term.tvs_of t))))
    in
    if not (List.is_empty a) then incr nonempty;
    if List.length a = max then incr cut;
    if not (Stdlib.( = ) a b) then incr differ
  done;
  check (sprintf "select_offsets: %d of 3000 differ" !differ) (!differ = 0);
  check (sprintf "select_offsets: nonempty %d, cut at max %d" !nonempty !cut)
    (!nonempty > 1000 && !cut > 300)

(* formulas: disjunct-sized atoms over the terms above, with repetitions *)
let gen_formula st =
  let a = gen st and b = gen st in
  match Random.State.int st 3 with
  | 0 -> Formula.eq a b
  | 1 -> Formula.neq a b
  | _ -> Formula.mk_or (Formula.leq a b) (Formula.eq (gen st) (int 0))

let () =
  let st = Random.State.make [| 13 |] in
  let differ = ref 0 and shared = ref 0 in
  for _ = 1 to 2000 do
    let lists =
      List.init (2 + Random.State.int st 3) ~f:(fun _ ->
          (* drawn from a pool of eight, each rebuilt from its seed, so that
             lists share disjuncts that are equal but not physically equal *)
          List.init (Random.State.int st 12) ~f:(fun _ ->
              gen_formula (Random.State.make [| Random.State.int st 8 |])))
    in
    let es = List.map lists ~f:G.entries_of in
    let xs = List.hd_exn lists and ys = List.nth_exn lists 1 in
    let exs = List.hd_exn es and eys = List.nth_exn es 1 in
    let ie = G.inter_entries exs eys in
    if not (Stdlib.( = ) (G.formulas_of ie) (G.inter xs ys)) then incr differ;
    if not (List.for_all ie ~f:(fun e -> List.exists exs ~f:(fun x -> phys_equal e x)))
    then incr differ;
    if not (Stdlib.( = ) (G.formulas_of (G.minus_entries eys exs)) (G.minus ys xs))
    then incr differ;
    if
      G.size_of_entries exs
      <> List.sum (module Int) xs ~f:Formula.ast_size
    then incr differ;
    let common = List.fold lists ~init:xs ~f:G.inter in
    let common_e = List.fold (List.tl_exn es) ~init:exs ~f:G.inter_entries in
    if not (List.is_empty common) then incr shared;
    if not (Stdlib.( = ) (G.formulas_of common_e) common) then incr differ;
    if
      not
        (Stdlib.( = )
           (G.question_entries common_e es)
           (G.question common lists))
    then incr differ
  done;
  check (sprintf "piece groups entries: %d differences in 2000" !differ) (!differ = 0);
  check (sprintf "piece groups: %d of 2000 with a common part" !shared) (!shared > 200)

(* the earlier [in_order], copied *)
let reference_in_order ~cands phi =
  let seen = Hash_set.Poly.create () in
  let acc = ref [] in
  Formula.iter_term phi ~f:(function
    | Term.Var (x, s, _) when Set.mem cands x && not (Hash_set.mem seen x) ->
        Hash_set.add seen x;
        acc := (x, s) :: !acc
    | _ -> ());
  List.rev !acc

let () =
  let st = Random.State.make [| 17 |] in
  let differ = ref 0 and found = ref 0 in
  for _ = 1 to 2000 do
    let phi =
      Formula.or_of (List.init (1 + Random.State.int st 8) ~f:(fun _ -> gen_formula st))
    in
    let cands =
      Set.Poly.of_list
        (List.filter (List.init 14 ~f:tv) ~f:(fun _ -> Random.State.bool st))
    in
    let a = reference_in_order ~cands phi and b = G.in_order ~cands phi in
    found := !found + List.length a;
    if not (Stdlib.( = ) a b) then incr differ
  done;
  check (sprintf "in_order: %d of 2000 differ" !differ) (!differ = 0);
  check (sprintf "in_order: %d variables found" !found) (!found > 2000)

(* [instantiate_int] reads each [nth] of its source once
   ([instantiate_int_dedup_reads]); the result must be the formula it builds
   reading every occurrence.  Random clauses in negation normal form: a
   disjunction of free reads and of integer existentials (one or two
   binders, reads at the binders plus a constant, some under a universal),
   with some disjuncts repeated so that reads repeat, in the plain, the
   equated and the nested form.  The fresh-name counter is reset before each
   of the two runs, so equal output is structural equality. *)
let seq_term st =
  match Random.State.int st 3 with
  | 0 -> var (Random.State.int st 3)
  | 1 -> T_seq.mk_concat se (var (Random.State.int st 3)) (var (Random.State.int st 3))
  | _ -> chain (1 + Random.State.int st 3) (var (Random.State.int st 3))

let read_atom st idx =
  let r = T_seq.mk_nth se (seq_term st) idx in
  match Random.State.int st 3 with
  | 0 -> Formula.eq r (int (Random.State.int st 3))
  | 1 -> Formula.neq r (gen st)
  | _ -> Formula.leq r (T_seq.mk_nth se (seq_term st) (gen st))

let existential st =
  let n = 1 + Random.State.int st 2 in
  let ks = List.init n ~f:(fun j -> Ident.Tvar (sprintf "k%d" j)) in
  let at k = T_int.mk_add (Term.mk_var k T_int.SInt) (int (Random.State.int st 2)) in
  let atoms =
    List.init (2 + Random.State.int st 3) ~f:(fun _ ->
        read_atom st (at (List.nth_exn ks (Random.State.int st n))))
  in
  let body =
    if Random.State.bool st then Formula.and_of atoms
    else Formula.mk_and (List.hd_exn atoms) (Formula.or_of (List.tl_exn atoms))
  in
  Formula.mk_exists (List.map ks ~f:(fun k -> (k, T_int.SInt))) body

let clause st =
  let items =
    List.init (2 + Random.State.int st 4) ~f:(fun _ ->
        match Random.State.int st 3 with
        | 0 -> read_atom st (gen st)
        | 1 -> existential st
        | _ ->
            Formula.mk_forall
              [ (Ident.Tvar "u", T_int.SInt) ]
              (Formula.mk_or
                 (read_atom st (Term.mk_var (Ident.Tvar "u") T_int.SInt))
                 (existential st)))
  in
  let items =
    items @ List.filter items ~f:(fun _ -> Random.State.bool st)
  in
  Formula.or_of (List.permute ~random_state:st items)

let () =
  let st = Random.State.make [| 20261004 |] in
  let forms = ref 0 and changed = ref 0 in
  for round = 1 to 600 do
    let phi = clause st in
    let equated = round % 2 = 0 and nested = round % 3 = 0 in
    let run dedup =
      Inst.instantiate_int_dedup_reads := dedup;
      Atomic.set Ident.tvar_count 1_000_000;
      Inst.instantiate_int ~equated ~nested phi
    in
    let a = run false and b = run true in
    Inst.instantiate_int_dedup_reads := true;
    incr forms;
    if not (Stdlib.( = ) a phi) then incr changed;
    check
      (sprintf "instantiate_int with reads deduplicated, clause %d: %s" round
         (Formula.str_of phi))
      (Stdlib.( = ) a b)
  done;
  (* the clauses must exercise the instantiation, not pass through it *)
  check (sprintf "instantiate_int: %d of %d clauses instantiated" !changed !forms)
    (!changed > 300);
  printf "instantiate_int reads dedup: %d clauses compared\n" !forms;
  printf "seqinst_fast_paths: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
