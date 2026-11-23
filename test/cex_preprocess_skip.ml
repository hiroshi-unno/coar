(* The fact MuStrat's refinement relies on when it does not preprocess a
 * counter-play that holds no copy of a refined key: a clause set shaped as a
 * derivation -- each predicate a fresh name with exactly one defining clause,
 * whose premises are further fresh names, and one query clause -- leaves no
 * clause with a predicate atom once it is preprocessed with resolution at an
 * unbounded threshold and nothing protected.  The refinement keeps only the
 * clauses of the preprocessed set that still have an atom, so for such a set
 * the empty set is what it would have read.
 *
 * 1. On random derivation trees over integers (one to four arguments per
 *    predicate, up to three premises per node, random linear side
 *    conditions, depth up to four), every clause left has no atom.
 * 2. Control: the same tree beside a small loop whose predicate has a
 *    recursive clause (so the graph has a cycle) keeps a clause with an
 *    atom on most draws (18 of 20 when written; on the others the rest of
 *    the problem lets the preprocessor settle the loop otherwise), so the
 *    check can fail and acyclicity is what the fact rests on.
 *
 * Run from the repository root:
 *   dune build test/cex_preprocess_skip.exe && ./_build/default/test/cex_preprocess_skip.exe *)

open Core

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let parse text =
  let file = Filename_unix.temp_file "cex_preprocess_skip" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  Sys_unix.remove file;
  pcsp

(* The preprocessor exactly as the refinement configures it: the file its
   [refine_preprocessor] field names by default.  Before that field existed
   the refinement built the record in the code as
   [Config.make true false Int.max_value 4 false]; the file must load to that
   very record (checked first below, field for field through the derived
   printer), so moving the choice into a file changed no field. *)
let refine_config =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename
         "./config/pcsat/preprocessor/mustrat_refine.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let () =
  let made =
    Preprocessing.Preprocessor.Config.make true false Int.max_value 4 false
  in
  let loaded = Preprocessing.Preprocessor.Config.to_yojson refine_config
  and built = Preprocessing.Preprocessor.Config.to_yojson made in
  check "the refinement's preprocessor file loads to the record built in code"
    (Yojson.Safe.equal loaded built);
  (* on a difference, print the differing fields, so that a failure says which
     default moved under the file *)
  (match (loaded, built) with
  | `Assoc l, `Assoc b ->
      let rec diff path l b =
        match (l, b) with
        | `Assoc l, `Assoc b ->
            (* a field at its default is left out of the printed record *)
            List.iter l ~f:(fun (k, v) ->
                match List.Assoc.find b ~equal:String.equal k with
                | Some w -> diff (path ^ "." ^ k) v w
                | None ->
                    printf "  %s.%s: file %s, code at the default\n" path k
                      (Yojson.Safe.to_string v));
            List.iter b ~f:(fun (k, w) ->
                if not (List.Assoc.mem l ~equal:String.equal k) then
                  printf "  %s.%s: file at the default, code %s\n" path k
                    (Yojson.Safe.to_string w))
        | _ ->
            if not (Yojson.Safe.equal l b) then
              printf "  %s: file %s, code %s\n" path (Yojson.Safe.to_string l)
                (Yojson.Safe.to_string b)
      in
      diff "" (`Assoc l) (`Assoc b)
  | _ -> ())

module P = Preprocessing.Preprocessor.Make (struct
  let config = refine_config
end)

let atom_clauses pcsp =
  let _, pcsp =
    P.preprocess pcsp
      ~purpose:
        (Preprocessing.Preprocessor.Purpose.Eliminate_keeping Set.Poly.empty)
  in
  PCSP.Problem.clauses_of pcsp
  |> Set.count ~f:(fun (_, pos, neg, _) ->
      not (Set.is_empty pos && Set.is_empty neg))

(* A random derivation tree as SMT-LIB text.  Node [n] is predicate [P_n]
   of arity [ar.(n)]; its clause derives [P_n(x_1..x_k)] from its children's
   atoms over fresh variables and a random linear condition.  With
   [~loop:true], an independent component is added whose predicate [L] has a
   recursive clause (a counter and a running sum, safe), so the dependency
   graph has a cycle. *)
let gen st ~loop =
  let ar = Array.create ~len:1024 0 in
  let decls = Buffer.create 256 and asserts = Buffer.create 1024 in
  let count = ref 0 in
  let rand_cond vars =
    match vars with
    | [] -> "true"
    | _ ->
        let v = List.nth_exn vars (Random.State.int st (List.length vars)) in
        let w = List.nth_exn vars (Random.State.int st (List.length vars)) in
        let c = Random.State.int st 7 - 3 in
        (match Random.State.int st 3 with
        | 0 -> sprintf "(<= %s (+ %s %d))" v w c
        | 1 -> sprintf "(= %s (+ %s %d))" v w c
        | _ -> sprintf "(>= %s %d)" v c)
  in
  let rec node depth =
    let n = !count in
    incr count;
    let k = 1 + Random.State.int st 4 in
    ar.(n) <- k;
    Buffer.add_string decls
      (sprintf "(declare-fun P_%d (%s) Bool)\n" n
         (String.concat ~sep:" " (List.init k ~f:(fun _ -> "Int"))));
    let nchildren =
      if depth >= 4 then 0 else Random.State.int st 4
    in
    let children = List.init nchildren ~f:(fun _ -> node (depth + 1)) in
    let head = List.init k ~f:(sprintf "x%d") in
    let body_vars = ref head in
    let atoms =
      List.mapi children ~f:(fun i c ->
          let vs = List.init ar.(c) ~f:(sprintf "y%d_%d" i) in
          body_vars := !body_vars @ vs;
          sprintf "(P_%d %s)" c (String.concat ~sep:" " vs))
    in
    let conds = List.init 2 ~f:(fun _ -> rand_cond !body_vars) in
    Buffer.add_string asserts
      (sprintf "(assert (forall (%s) (=> (and %s) (P_%d %s))))\n"
         (String.concat ~sep:" "
            (List.map !body_vars ~f:(sprintf "(%s Int)")))
         (String.concat ~sep:" " (atoms @ conds))
         n (String.concat ~sep:" " head));
    n
  in
  let root = node 0 in
  let qs = List.init ar.(root) ~f:(sprintf "q%d") in
  Buffer.add_string asserts
    (sprintf "(assert (forall (%s) (=> (and (P_%d %s) %s) false)))\n"
       (String.concat ~sep:" " (List.map qs ~f:(sprintf "(%s Int)")))
       root (String.concat ~sep:" " qs) (rand_cond qs));
  if loop then (
    Buffer.add_string decls "(declare-fun L (Int Int) Bool)\n";
    Buffer.add_string asserts
      "(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (L x y))))\n\
       (assert (forall ((x Int) (y Int)) (=> (L x y) (L (+ x 1) (+ y x)))))\n\
       (assert (forall ((x Int) (y Int)) (=> (and (L x y) (< y 0)) false)))\n");
  ( sprintf "(set-logic HORN)\n%s%s(check-sat)\n" (Buffer.contents decls)
      (Buffer.contents asserts),
    !count )

let () =
  let st = Random.State.make [| 20261015 |] in
  let trees = 60 and loops = 20 in
  for i = 1 to trees do
    let text, n = gen st ~loop:false in
    let left = atom_clauses (parse text) in
    check (sprintf "tree %d (%d predicates): %d clause(s) with an atom left" i n left)
      (left = 0)
  done;
  let caught = ref 0 in
  for _ = 1 to loops do
    let text, _ = gen st ~loop:true in
    if atom_clauses (parse text) > 0 then incr caught
  done;
  check (sprintf "control: a cycle leaves an atom (%d of %d)" !caught loops)
    (!caught > 0);
  printf "cex_preprocess_skip: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
