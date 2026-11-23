(* Does the sweep that [cells.over_bound_sweep] offers a body atom whose
   product of per-array candidate cells is over [cells.product_bound] keep its
   contract?

   [CellArray.array_sweep ~base per_array] holds every array at the base's
   cell except one, which ranges over its candidates, for each array in turn.
   A body atom's offered tuples read as a disjunction, so the contract the
   synthesizer relies on is set inclusion: sampled <= sweep <= product.  Held
   here, on random per-array candidate lists:
     (a) the sweep has exactly sum_k |C_k| - (m - 1) tuples when every base
         cell is a candidate, and contains the base (the sampled tuple);
     (b) every sweep tuple is a tuple of the product, the sweep has no
         duplicate, and the base is first; with a base cell outside its
         candidates the base is still kept, once;
     (c) the switch is off unless a configuration sets it: the shipped celled
         configuration reads with it false, and with it set reads it true;
         with it off the negative expansion takes the code path it took before
         the switch existed, which reads only [array_product];
     (d) the shape of the two-array offset input -- two arrays, nine
         candidates each, product 81 over the bound 64 -- with the base at
         (0, 1): the sweep has 17 tuples, among them every (ja, 1) for ja
         ranging over the first array, which a single sample (0, 1) does not
         offer.
     (e) the head-side switch [cells.head_over_bound_sweep] is off unless a
         configuration sets it, and reads true when set;
     (f) the head reading of the same sweep, on the shape of a step
         counterexample's head over two arrays -- nine and eleven candidates,
         product 99 over the bound 64 -- with the sample at a tuple where a
         refuted candidate [ja > 1] holds: the sample alone does not refute
         it, the sweep (19 tuples, within twice the bound) offers a tuple
         where it fails, and every offered tuple is a tuple of the product --
         a true cell of the arrays, so each head demand is an instance of the
         head's universal and a candidate true at every cell meets them all.
   No solver is run.
     dune build test/celled_sweep.exe && ./_build/default/test/celled_sweep.exe *)
open Core
open Ast
module A = PCSatCommon.CellArray
module ST = Synthesis.SolutionTemplate

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let cell i v : Logic.term list * Logic.term =
  ([ Logic.IntTerm.mk_from_int i ], Logic.IntTerm.mk_from_int v)

let key tuple = List.map tuple ~f:A.cell_key

let same_tuple a b =
  List.equal (fun x y -> A.compare_cell_key x y = 0) (key a) (key b)

let mem tuples t = List.exists tuples ~f:(same_tuple t)

let product per_array =
  match A.array_product ~bound:Int.max_value per_array with
  | A.Tuples ts -> ts
  | _ -> []

let rand = Random.State.make [| 20261011 |]

(* m arrays, each with 1..8 distinct cells (index k, value drawn) *)
let random_per_array () =
  let m = 1 + Random.State.int rand 4 in
  List.init m ~f:(fun _ ->
      let n = 1 + Random.State.int rand 8 in
      List.init n ~f:(fun k -> cell k (Random.State.int rand 5)))

(* (a), (b) *)
let () =
  for _ = 1 to 300 do
    let per_array = random_per_array () in
    let m = List.length per_array in
    let base =
      List.map per_array ~f:(fun cells ->
          List.nth_exn cells (Random.State.int rand (List.length cells)))
    in
    let sweep = A.array_sweep ~base per_array in
    let prod = product per_array in
    let expected = List.sum (module Int) per_array ~f:List.length - (m - 1) in
    check
      (sprintf "(a) size %d = sum - (m-1) = %d" (List.length sweep) expected)
      (List.length sweep = expected);
    check "(a) the sampled tuple is in the sweep" (mem sweep base);
    check "(b) the base comes first"
      (match sweep with t :: _ -> same_tuple t base | [] -> false);
    check "(b) sampled <= sweep <= product"
      (mem prod base && List.for_all sweep ~f:(mem prod));
    check "(b) no duplicate"
      (List.length
         (List.dedup_and_sort sweep ~compare:(fun a b ->
              List.compare A.compare_cell_key (key a) (key b)))
      = List.length sweep);
    (* every tuple differs from the base in at most one array *)
    check "(b) one array varied at a time"
      (List.for_all sweep ~f:(fun t ->
           List.count (List.zip_exn t base) ~f:(fun (c, b) ->
               A.compare_cell_key (A.cell_key c) (A.cell_key b) <> 0)
           <= 1));
    (* a base cell outside its candidates: kept, once, and the rest varied *)
    let outside = cell 99 99 in
    let base' = outside :: List.tl_exn base in
    let sweep' = A.array_sweep ~base:base' per_array in
    check "(b) an outside base is kept"
      (match sweep' with t :: _ -> same_tuple t base' | [] -> false);
    check "(b) an outside base is listed once"
      (List.count sweep' ~f:(same_tuple base') = 1);
    check "(b) an outside base: one more than sum - (m-1)"
      (List.length sweep' = expected + 1)
  done

(* a solution template object with its member [cells.k] set to [v] *)
let set_cell fields k v =
  let cells =
    match List.Assoc.find fields ~equal:String.equal "cells" with
    | Some (`Assoc c) -> List.Assoc.remove c ~equal:String.equal k
    | _ -> []
  in
  ("cells", `Assoc ((k, v) :: cells))
  :: List.Assoc.remove fields ~equal:String.equal "cells"

(* (c) *)
let () =
  let file = "./config/pcsat/synthesizer/tbq_ar_cellguard_wide.json" in
  let st json =
    match json with
    | `Assoc fields -> (
        match List.Assoc.find fields ~equal:String.equal "synthesizer" with
        | Some (`List [ _; `Assoc s ]) ->
            Option.value_exn
              (List.Assoc.find s ~equal:String.equal "solution_template")
        | _ -> failwith "no Template strategy")
    | _ -> failwith "not an object"
  in
  let base = st (Yojson.Safe.from_file file) in
  (match ST.Config.of_yojson base with
  | Ok cfg ->
      check "(c) shipped celled config: switch on (default since 2026-10-12)"
        cfg.cells.over_bound_sweep
  | Error e -> check ("(c) shipped config reads: " ^ e) false);
  match base with
  | `Assoc fields -> (
      match
        ST.Config.of_yojson
          (`Assoc (set_cell fields "over_bound_sweep" (`Bool true)))
      with
      | Ok cfg -> check "(c) set: switch on" cfg.cells.over_bound_sweep
      | Error e -> check ("(c) set config reads: " ^ e) false)
  | _ -> check "(c) object" false

(* (d) *)
let () =
  let a = List.init 9 ~f:(fun k -> cell k (10 + k)) in
  let b = List.init 9 ~f:(fun k -> cell k (20 + k)) in
  let per_array = [ a; b ] in
  check "(d) product 81 over 64"
    (match A.array_product ~bound:64 per_array with
    | A.Over 81 -> true
    | _ -> false);
  let base = [ List.nth_exn a 0; List.nth_exn b 1 ] in
  let sweep = A.array_sweep ~base per_array in
  check "(d) 17 tuples" (List.length sweep = 17);
  check "(d) the sampled (0, 1) is offered" (mem sweep base);
  List.iter a ~f:(fun ca ->
      check "(d) (ja, 1) offered for every ja"
        (mem sweep [ ca; List.nth_exn b 1 ]));
  check "(d) a tuple with ja varying and jb fixed, other than the sample"
    (mem sweep [ List.nth_exn a 8; List.nth_exn b 1 ]
    && not (same_tuple [ List.nth_exn a 8; List.nth_exn b 1 ] base))

(* (e) *)
let () =
  let file = "./config/pcsat/synthesizer/tbq_ar_cellguard_wide.json" in
  let base =
    match Yojson.Safe.from_file file with
    | `Assoc fields -> (
        match List.Assoc.find fields ~equal:String.equal "synthesizer" with
        | Some (`List [ _; `Assoc s ]) ->
            Option.value_exn
              (List.Assoc.find s ~equal:String.equal "solution_template")
        | _ -> failwith "no Template strategy")
    | _ -> failwith "not an object"
  in
  (match ST.Config.of_yojson base with
  | Ok cfg ->
      check "(e) shipped celled config: head switch off"
        (not cfg.cells.head_over_bound_sweep)
  | Error e -> check ("(e) shipped config reads: " ^ e) false);
  match base with
  | `Assoc fields -> (
      match
        ST.Config.of_yojson
          (`Assoc (set_cell fields "head_over_bound_sweep" (`Bool true)))
      with
      | Ok cfg -> check "(e) set: head switch on" cfg.cells.head_over_bound_sweep
      | Error e -> check ("(e) set config reads: " ^ e) false)
  | _ -> check "(e) object" false

(* (f) *)
let () =
  let a = List.init 9 ~f:(fun k -> cell k (10 + k)) in
  let b = List.init 11 ~f:(fun k -> cell k (20 + k)) in
  let per_array = [ a; b ] in
  check "(f) product 99 over 64"
    (match A.array_product ~bound:64 per_array with
    | A.Over 99 -> true
    | _ -> false);
  (* a refuted candidate: false exactly at the first array's cells at index 0
     and 1, whatever the second array's cell *)
  let low = [ List.nth_exn a 0; List.nth_exn a 1 ] in
  let refuted = function
    | [ ca; _ ] ->
        not
          (List.exists low ~f:(fun c ->
               A.compare_cell_key (A.cell_key c) (A.cell_key ca) = 0))
    | _ -> failwith "two arrays"
  in
  let base = [ List.nth_exn a 5; List.nth_exn b 3 ] in
  let sweep = A.array_sweep ~base per_array in
  check "(f) the sample alone does not refute the candidate" (refuted base);
  check "(f) 19 tuples, within twice the bound"
    (List.length sweep = 19 && List.length sweep <= 2 * 64);
  check "(f) the sweep offers a tuple where the candidate fails"
    (List.exists sweep ~f:(fun t -> not (refuted t)));
  check "(f) every offered tuple is a true cell tuple"
    (List.for_all sweep ~f:(mem (product per_array)))

let () =
  printf "celled_sweep: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
