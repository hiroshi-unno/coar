(* Are the three clause-free images of the clausal form what the clausal form
   gives?  [Logic.BoolTerm.cnf_has_disjunctive_head ?keep],
   [cnf_pure_fvs_of] and [cnf_body_names_heads_of] each claim, on a formula
   in NNF with no [let], to equal a function of the clauses
   [cnf_of exi_senv uni_senv t] builds, computed without building them:
   - [cnf_has_disjunctive_head ~keep t] is [Some b], [b] whether some clause
     has two or more distinct positive atoms that [keep] accepts;
   - [cnf_pure_fvs_of t] is [Some] the union of the free variables of the
     clauses' pure parts;
   - [cnf_body_names_heads_of id_of t] is [Some] the set of the clauses'
     (strictly increasing list of the ids of the unknowns their negative
     atoms apply, positive atoms as none / the one atom / two or more).
   Each is compared with that function of [cnf_of]'s clauses on random
   let-free NNF formulas over unknowns of arity 0, 1 and 2, integer
   comparisons, Boolean variables, [true] and [false] leaves, nested
   conjunctions and disjunctions and Boolean equalities.  [keep] ranges over
   the default, a random set of unknowns, and the set the Horn-renaming
   refusal passes (the unknowns that may not be renamed: a random
   "given" set and those in a pure part).  A mismatch is printed after
   greedy shrinking (a node replaced by one of its operands, an operand
   dropped, a node replaced by [true] or [false]) to a formula on which no
   single step keeps the mismatch.  The run is seeded and fixed in size, so
   its tally is the same on every run of one build.  Formulas whose clause
   count bound exceeds 4096 are regenerated, so that [cnf_of] stays cheap;
   the number regenerated is printed.

   Coverage: the tally also counts formulas on which each image's answer is
   nontrivial (a disjunctive head; a nonempty set of pure free variables;
   two or more clause shapes), and fails if any count is below a floor, so a
   generator that stopped reaching the cases cannot pass vacuously.

   Build and run from the repository root with
     dune build test/cnf_image.exe && ./_build/default/test/cnf_image.exe *)

open Core
open Common.Ext
open Ast
module B = Logic.BoolTerm
module E = Logic.ExtTerm

let count = 20_000
let clause_cap = 4096

(* unknowns P0..P5 of arities 0, 1, 2, 0, 1, 2; P<i> has the id i *)
let preds = List.init 6 ~f:(fun i -> (Ident.Tvar (sprintf "P%d" i), i mod 3))
let xs = List.init 2 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))
let bs = List.init 2 ~f:(fun i -> Ident.Tvar (sprintf "b%d" i))

let exi_senv =
  Map.Poly.of_alist_exn
    (List.map preds ~f:(fun (p, ar) ->
         ( p,
           Logic.Sort.mk_fun
             (List.init ar ~f:(fun _ -> Logic.IntTerm.SInt) @ [ B.SBool ]) )))

let uni_senv =
  Map.Poly.of_alist_exn
    (List.map xs ~f:(fun x -> (x, Logic.IntTerm.SInt))
    @ List.map bs ~f:(fun b -> (b, B.SBool)))

(* a deterministic naming: the image and the reference may meet the unknowns
   in different orders, so the id cannot be the order of first use *)
let id_of (Ident.Tvar name) = Int.of_string (String.drop_prefix name 1)

(* the formulas, as a tree the shrinker can edit *)
type f =
  | Atom of int * int list * bool (* unknown, argument variables, positive *)
  | Cmp of int * int (* x_i >= c *)
  | Cmp2 (* x0 >= x1 *)
  | BVar of int * bool
  | Tru
  | Fls
  | And of f list
  | Or of f list
  | Eq of f * f

let rec to_term = function
  | Atom (p, args, pos) ->
      let pv, _ = List.nth_exn preds p in
      let a =
        if List.is_empty args then E.mk_var pv
        else
          E.mk_var_app pv
            (List.map args ~f:(fun i -> E.mk_var (List.nth_exn xs i)))
      in
      if pos then a else B.neg_of a
  | Cmp (i, c) -> E.geq_of (E.mk_var (List.nth_exn xs i)) (E.mk_int (Z.of_int c))
  | Cmp2 -> E.geq_of (E.mk_var (List.nth_exn xs 0)) (E.mk_var (List.nth_exn xs 1))
  | BVar (i, pos) ->
      let b = E.mk_var (List.nth_exn bs i) in
      if pos then b else B.neg_of b
  | Tru -> B.mk_bool true
  | Fls -> B.mk_bool false
  | And l -> nest (B.mk_and ()) l
  | Or l -> nest (B.mk_or ()) l
  | Eq (a, b) -> B.mk_apps (B.mk_eq B.SBool) [ to_term a; to_term b ]

(* binary applications, left-nested, keeping [true]/[false] operands (unlike
   [and_of]/[or_of], which would drop or stop at them) *)
and nest op = function
  | [] -> assert false
  | [ t ] -> to_term t
  | t :: ts ->
      List.fold ts ~init:(to_term t) ~f:(fun acc u ->
          B.mk_apps op [ acc; to_term u ])

let rec random_f rng depth =
  if depth = 0 || Random.State.int rng 5 = 0 then
    match Random.State.int rng 10 with
    | 0 | 1 | 2 | 3 ->
        let p = Random.State.int rng 6 in
        let ar = snd (List.nth_exn preds p) in
        Atom
          ( p,
            List.init ar ~f:(fun _ -> Random.State.int rng 2),
            Random.State.bool rng )
    | 4 -> Cmp (Random.State.int rng 2, Random.State.int rng 3)
    | 5 -> Cmp2
    | 6 -> BVar (Random.State.int rng 2, Random.State.bool rng)
    | 7 -> Tru
    | _ -> Fls
  else
    match Random.State.int rng 9 with
    | 0 -> Eq (random_f rng (depth - 1), random_f rng (depth - 1))
    | k ->
        let l =
          List.init
            (2 + Random.State.int rng 2)
            ~f:(fun _ -> random_f rng (depth - 1))
        in
        if k <= 4 then And l else Or l

(* the one-step edits of the shrinker *)
let rec shrinks = function
  | Atom _ | Cmp _ | Cmp2 | BVar _ | Tru | Fls -> []
  | (And l | Or l) as t ->
      let mk l' = match t with And _ -> And l' | _ -> Or l' in
      l
      @ [ Tru; Fls ]
      @ (if List.length l > 2 then
           List.init (List.length l) ~f:(fun i ->
               mk (List.filteri l ~f:(fun j _ -> j <> i)))
         else [])
      @ List.concat_mapi l ~f:(fun i c ->
            List.map (shrinks c) ~f:(fun c' ->
                mk (List.mapi l ~f:(fun j d -> if i = j then c' else d))))
  | Eq (a, b) ->
      [ a; b; Tru; Fls ]
      @ List.map (shrinks a) ~f:(fun a' -> Eq (a', b))
      @ List.map (shrinks b) ~f:(fun b' -> Eq (a, b'))

let rec minimise fails t =
  match List.find (shrinks t) ~f:fails with
  | Some t' -> minimise fails t'
  | None -> t

let nnf f = B.nnf_of (to_term f)
let cnf t = Set.to_list (B.cnf_of exi_senv uni_senv t)

(* the references, each a function of [cnf_of]'s clauses *)
let ref_disjunctive keep t =
  List.exists (cnf t) ~f:(fun (ps, _, _) ->
      Set.count ps ~f:keep >= 2)

let ref_pure_fvs t =
  Set.Poly.union_list
    (List.map (cnf t) ~f:(fun (_, _, phi) -> Logic.Term.fvs_of phi))

let ref_body_names_heads t =
  Set.Poly.of_list
    (List.map (cnf t) ~f:(fun (ps, ns, _) ->
         let names =
           List.dedup_and_sort ~compare:Int.compare
             (List.map (Set.to_list ns) ~f:(fun n ->
                  id_of (Logic.Term.pvar_of_atom n)))
         in
         let head =
           match Set.to_list ps with
           | [] -> `Zero
           | [ a ] -> `One a
           | _ -> `Many
         in
         (names, head)))

let keep_of_set s a = Set.mem s (Logic.Term.pvar_of_atom a)

(* the keep sets checked on each formula: the default, a random set of
   unknowns, and the Horn-renaming refusal's (unknowns given as fixed or
   occurring in a pure part) *)
let keeps rng t =
  let rand_set () =
    Set.Poly.of_list
      (List.filter_map preds ~f:(fun (p, _) ->
           if Random.State.bool rng then Some p else None))
  in
  let in_pure =
    Set.filter (ref_pure_fvs t) ~f:(Map.Poly.mem exi_senv)
  in
  let given = rand_set () in
  [
    ("default", None);
    ("random", Some (keep_of_set (rand_set ())));
    ("refusal", Some (keep_of_set (Set.union given in_pure)));
  ]

let str_fvs s =
  String.concat ~sep:","
    (List.map (Set.to_list s) ~f:Ident.name_of_tvar)

let str_heads s =
  String.concat ~sep:" "
    (List.map (Set.to_list s) ~f:(fun (ns, h) ->
         sprintf "([%s],%s)"
           (String.concat ~sep:";" (List.map ns ~f:Int.to_string))
           (match h with
           | `Zero -> "0"
           | `One a -> E.str_of a
           | `Many -> "many")))

let fails = ref 0
let oks = ref 0

(* the first 20 mismatches are minimised and printed; the rest are counted *)
let report name bad f explain =
  incr fails;
  if !fails <= 20 then
    let t = nnf (minimise bad f) in
    printf "FAIL %s on (minimised) %s\n  %s\n%!" name (E.str_of t) (explain t)

let () =
  let rng = Random.State.make [| 26112026 |] in
  let regenerated = ref 0 in
  let nontrivial_disj = ref 0
  and nontrivial_fvs = ref 0
  and nontrivial_heads = ref 0 in
  let n = ref 0 in
  while !n < count do
    let f = random_f rng (1 + Random.State.int rng 4) in
    let t = nnf f in
    if B.cnf_clause_bound exi_senv uni_senv t > clause_cap then
      incr regenerated
    else (
      incr n;
      (* the disjunctive-head image, under each keep set *)
      List.iter (keeps rng t) ~f:(fun (kname, keep) ->
          let keep_ref = Option.value keep ~default:(fun _ -> true) in
          let bad f =
            let t = nnf f in
            B.cnf_clause_bound exi_senv uni_senv t <= clause_cap
            &&
            let img =
              match keep with
              | None -> B.cnf_has_disjunctive_head exi_senv uni_senv t
              | Some keep -> B.cnf_has_disjunctive_head ~keep exi_senv uni_senv t
            in
            not (Option.equal Bool.equal img (Some (ref_disjunctive keep_ref t)))
          in
          if bad f then
            report
              (sprintf "cnf_has_disjunctive_head keep=%s" kname)
              bad f
              (fun t ->
                sprintf "image %s, clauses %b"
                  (Option.value_map ~default:"None" ~f:Bool.to_string
                     (match keep with
                     | None -> B.cnf_has_disjunctive_head exi_senv uni_senv t
                     | Some keep ->
                         B.cnf_has_disjunctive_head ~keep exi_senv uni_senv t))
                  (ref_disjunctive keep_ref t))
          else (
            incr oks;
            if String.equal kname "default" && ref_disjunctive keep_ref t then
              incr nontrivial_disj));
      (* the pure parts' free variables *)
      let bad f =
        let t = nnf f in
        B.cnf_clause_bound exi_senv uni_senv t <= clause_cap
        &&
        match B.cnf_pure_fvs_of exi_senv uni_senv t with
        | Some s -> not (Set.equal s (ref_pure_fvs t))
        | None -> true
      in
      if bad f then
        report "cnf_pure_fvs_of" bad f (fun t ->
            sprintf "image {%s}, clauses {%s}"
              (Option.value_map ~default:"None" ~f:str_fvs
                 (B.cnf_pure_fvs_of exi_senv uni_senv t))
              (str_fvs (ref_pure_fvs t)))
      else (
        incr oks;
        if not (Set.is_empty (ref_pure_fvs t)) then incr nontrivial_fvs);
      (* the body names and heads *)
      let bad f =
        let t = nnf f in
        B.cnf_clause_bound exi_senv uni_senv t <= clause_cap
        &&
        match B.cnf_body_names_heads_of id_of exi_senv uni_senv t with
        | Some s -> not (Set.equal s (ref_body_names_heads t))
        | None -> true
      in
      if bad f then
        report "cnf_body_names_heads_of" bad f (fun t ->
            sprintf "image {%s}, clauses {%s}"
              (Option.value_map ~default:"None" ~f:str_heads
                 (B.cnf_body_names_heads_of id_of exi_senv uni_senv t))
              (str_heads (ref_body_names_heads t)))
      else (
        incr oks;
        if Set.length (ref_body_names_heads t) >= 2 then incr nontrivial_heads))
  done;
  let floor = count / 20 in
  List.iter
    [
      ("disjunctive heads", !nontrivial_disj);
      ("nonempty pure free variables", !nontrivial_fvs);
      ("two or more clause shapes", !nontrivial_heads);
    ]
    ~f:(fun (what, k) ->
      printf "coverage: %d formulas with %s\n" k what;
      if k < floor then (
        incr fails;
        printf "FAIL coverage: %s below %d\n" what floor));
  printf "%d formulas (%d regenerated over %d clauses)\n" count !regenerated
    clause_cap;
  printf "%d ok, %d failed\n" !oks !fails;
  if !fails > 0 then exit 1
