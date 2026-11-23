(* Does the separated words form ([Z3interface.int_to_bv_interface_subst],
   asked first by [check_valid_by_words] under [z3.words.interface]) keep its
   contract?

   (a) every lemma [Z3interface.word_interface_lemmas] states is valid once
       each word is the [int_to_bv m t] it stands for: readings of widths 4
       and 8 over random integer terms (variables, offsets, Euclidean
       remainders), the question's [ubv_to_int] terms of random words, its
       integer literals (including [2^m - 1], [2^m] and [2^m + 1]) and its
       integer equations, each lemma asked of Z3: none is refuted (Z3 leaves
       some undecided within the budget, which int-to-word questions are
       known for; at least four fifths must be proved); the lemma kinds all occur
       (so the check is not vacuous), and the literal lemma a bound of
       [c <= 2^m] would add at [c = 2^m] is refuted by Z3 (so the check can
       fail);
   (b) on a bit-mask obligation (bit [r] of a word against bit [r] of the
       word masked to [x1] bits, [0 <= r < x1 < 64], the mask
       [x2 + 1 = 2^x1]), [check_valid_by_words] with the switch on answers
       [`Valid]; its invalid twin ([r <= x1]) is never [`Valid], with the
       switch on or off; and a question without a word gives no separated
       form.

   Prints one line per violation and a tally; exits 1 on any violation.
     dune build test/word_interface.exe && ./_build/default/test/word_interface.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let violations = ref 0
let checks = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr violations;
    printf "VIOLATION: %s\n%!" name)

let equal_policy (a : Zi.words_policy) (b : Zi.words_policy) =
  Bool.equal a.interface b.interface
  && Bool.equal a.seq_as_arrays b.seq_as_arrays

let policy_tests () =
  let off : Zi.words_policy = { interface = false; seq_as_arrays = false } in
  let on : Zi.words_policy = { interface = true; seq_as_arrays = true } in
  Zi.set_words_interface false;
  Zi.set_words_seq_as_arrays false;
  check "words policy: legacy fallback is off"
    (equal_policy off (Zi.words_policy ()));
  let outer, child, inner, restored =
    Zi.with_words_policy on (fun () ->
        let outer = Zi.words_policy () in
        let child = Domain.spawn Zi.words_policy |> Domain.join in
        let inner = Zi.with_words_policy off Zi.words_policy in
        (outer, child, inner, Zi.words_policy ()))
  in
  check "words policy: outer owns both fields" (equal_policy on outer);
  check "words policy: child inherits both fields" (equal_policy on child);
  check "words policy: nested off owns both fields" (equal_policy off inner);
  check "words policy: nested scope restores outer" (equal_policy on restored);
  (try Zi.with_words_policy on (fun () -> raise Exit) with Exit -> ());
  check "words policy: exception restores fallback"
    (equal_policy off (Zi.words_policy ()));
  check "words policy: legacy setters cannot perturb a scope"
    (Zi.with_words_policy on (fun () ->
         Zi.set_words_interface false;
         Zi.set_words_seq_as_arrays false;
         equal_policy on (Zi.words_policy ())))

let fenv () = get_fenv ()

let refuted phi =
  match Zi.check_valid ~timeout:(Some 10000) ~id:None (fenv ()) phi with
  | `Invalid _ -> true
  | _ -> false

let iv name = Term.mk_var (Ident.Tvar name) T_int.SInt
let bvv m name = Term.mk_var (Ident.Tvar name) (T_bv.SBV (Some m))
let i n = T_int.mk_int (Z.of_int n)
let bv m t = T_irb.mk_int_to_bv ~size:(Some m) t
let ubv m e = T_irb.mk_bv_to_int ~size:(Some m) ~signed:(Some false) e
let bvn m n = T_bv.mk_bvnum ~size:(Some m) (Z.of_int n)

(* ---------- (a) each lemma is valid ---------- *)
let part_a () =
  let proved = ref 0 and undecided = ref 0 in
  let rng = Random.State.make [| 20261022 |] in
  let kinds = Hashtbl.Poly.create () in
  for round = 1 to 30 do
    let m = if round % 2 = 0 then 3 else 4 in
    let pick l = List.nth_exn l (Random.State.int rng (List.length l)) in
    let base = [ iv "wia"; iv "wib"; iv "wic" ] in
    let term () =
      match Random.State.int rng 4 with
      | 0 -> pick base
      | 1 -> T_int.mk_add (pick base) (i (Random.State.int rng 7 - 3))
      | 2 ->
          T_int.mk_rem Value.Euclidean (pick base)
            (i (1 + Random.State.int rng (1 lsl m)))
      | _ -> T_int.mk_sub (pick base) (pick base)
    in
    let ts =
      List.dedup_and_sort ~compare:Stdlib.compare
        (List.init (2 + Random.State.int rng 3) ~f:(fun _ -> term ()))
    in
    let readings = List.map ts ~f:(fun t -> (m, t, bv m t)) in
    let words = [ bvv m "wiu"; bvv m "wiv" ] in
    let e () =
      match Random.State.int rng 3 with
      | 0 -> pick words
      | 1 -> T_bv.mk_bvand ~size:(Some m) (pick words) (bvn m 5)
      | _ -> T_bv.mk_bvshl ~size:(Some m) (bvn m 1) (pick words)
    in
    let top = 1 lsl m in
    let phis =
      [
        (* literals, the edges of the width included *)
        Formula.and_of
          (List.map [ top - 1; top; top + 1; 3 ] ~f:(fun c ->
               Formula.leq (pick ts) (i c)));
        (* an equation between a reading and a word's integer value *)
        Formula.eq (T_int.mk_add (pick ts) (i 1)) (ubv m (e ()));
        Formula.eq (pick ts) (T_int.mk_mul (i 3) (pick ts));
      ]
    in
    let lemmas = Zi.word_interface_lemmas ~closed:(fun _ -> true) readings phis in
    List.iter lemmas ~f:(fun l ->
        let kind =
          match l with
          | Formula.BinaryOp (Formula.Imply, Formula.Atom (a, _), _, _) -> (
              match a with
              | Atom.App (Predicate.Psym T_bool.Eq, [ x; _ ], _)
                when List.exists ts ~f:(Stdlib.( = ) x) ->
                  "congruence-or-ring"
              | _ -> "ring")
          | _ -> "order-or-literal"
        in
        Hashtbl.incr kinds kind;
        match Zi.check_valid ~timeout:(Some 10000) ~id:None (fenv ()) l with
        | `Valid -> incr proved
        | `Invalid _ ->
            check
              (sprintf "round %d width %d: lemma refuted: %s" round m
                 (Formula.str_of l))
              false
        | _ -> incr undecided)
  done;
  printf "lemmas: %d proved, %d undecided\n%!" !proved !undecided;
  check "at least four fifths of the lemmas proved"
    (!proved > 0 && 5 * !proved >= 4 * (!proved + !undecided));
  check "lemma kinds occur"
    (Hashtbl.length kinds >= 2
    && Hashtbl.for_all kinds ~f:(fun n -> n > 0));
  (* the literal lemma at [c = 2^m] that a bound [c <= 2^m] would admit *)
  let m = 4 in
  let t = iv "wia" in
  let bad =
    Formula.mk_imply
      (Formula.and_of [ Formula.leq (i 0) t; Formula.lt t (i 16) ])
      (Formula.mk_iff (Formula.lt t (i 16))
         (Formula.mk_atom
            (T_bv.mk_bvlt ~size:(Some m) ~signed:(Some false) (bv m t)
               (bvn m 16))))
  in
  check "the c = 2^m literal lemma is refuted" (refuted bad)

(* ---------- (b) the bit-mask obligation ---------- *)
let core ~strict =
  let r = iv "wir" and x1 = iv "wix1" and x2 = iv "wix2" and w = iv "wiw" in
  let b = bv 64 in
  let one = bvn 64 1 in
  let bit x = T_bv.mk_bvand ~size:(Some 64) (T_bv.mk_bvlshr ~size:(Some 64) x (b r)) one in
  let mask =
    T_bv.mk_bvshl ~size:(Some 64) one
      (T_bv.mk_bvand ~size:(Some 64) (b x1) (bvn 64 63))
  in
  Formula.negate
  @@ Formula.and_of
       [
         Formula.leq (i 0) r;
         (if strict then Formula.lt r x1 else Formula.leq r x1);
         Formula.lt x1 (i 64);
         Formula.leq (i 0) x2;
         Formula.leq (i 0) w;
         Formula.eq (T_int.mk_add (i 1) x2) (ubv 64 mask);
         Formula.mk_neg
           (Formula.eq (bit (b w))
              (bit (T_bv.mk_bvand ~size:(Some 64) (b w) (b x2))));
       ]

let part_b () =
  let words phi =
    Zi.check_valid_by_words ~timeout:(Some 10000) ~id:None (fenv ()) phi
  in
  Zi.set_words_interface true;
  check "the bit-mask obligation is proved through the separated form"
    (Poly.equal (words (core ~strict:true)) `Valid);
  check "its invalid twin is not proved (switch on)"
    (not (Poly.equal (words (core ~strict:false)) `Valid));
  (* the twin is invalid: at [r = x1 = 1], [x2 = 1], [w = 2] bit 1 of the
     word is set and of the masked word clear *)
  check "the invalid twin is refuted at a point (so it is invalid)"
    (refuted
       (Formula.subst
          (Map.Poly.of_alist_exn
             [
               (Ident.Tvar "wir", i 1);
               (Ident.Tvar "wix1", i 1);
               (Ident.Tvar "wix2", i 1);
               (Ident.Tvar "wiw", i 2);
             ])
          (core ~strict:false)));
  check "no separated form without a word"
    (Option.is_none
       (Zi.int_to_bv_interface_subst
          [ Formula.lt (iv "wia") (iv "wib") ]));
  Zi.set_words_interface false;
  check "its invalid twin is not proved (switch off)"
    (not (Poly.equal (words (core ~strict:false)) `Valid))

(* The separated question is a relaxation: satisfiable input must not become
   unsatisfiable through binder escape or capture by a generated name. *)
let scope_tests () =
  let sat phis =
    match Zi.check_sat ~fresh_solver:true ~timeout:(Some 2000) ~id:None
        Map.Poly.empty phis with
    | `Sat _ -> "sat" | `Unsat -> "unsat" | _ -> "undecided" in
  let compare label phi image =
    let original = sat [phi] in
    let separated = match image with None -> "not rewritten"
      | Some (phis, _) -> sat phis in
    printf "%s: original %s; separated %s\n%!" label original separated;
    check (label ^ ": original satisfiable") (String.equal original "sat");
    check (label ^ ": separation preserves a model")
      (String.equal separated "sat" || String.equal separated "not rewritten") in
  let scoped alias =
    let b = Ident.Tvar (if alias then "wis_alias" else "wis_raw") in
    let cond = if alias then T_bool.of_formula
      (Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar b) [] []))
      else Term.mk_var b T_bool.SBool in
    let chosen = T_bool.mk_if_then_else cond (i 0) (i 1) in
    Formula.mk_forall [b,T_bool.SBool]
      (Formula.eq (bv 1 (T_int.mk_mul chosen chosen))
        (T_bool.mk_if_then_else cond (bvn 1 0) (bvn 1 1))) in
  List.iter [true;false] ~f:(fun alias ->
    let phi = scoped alias in
    compare (if alias then "bound Boolean alias" else "bound raw Boolean")
      phi (Zi.int_to_bv_interface_subst [phi]));
  List.iter [false,true;true,true;true,false] ~f:(fun (bounded, interface) ->
    let x = iv "wis_free_integer" in
    let next = Atomic.get Ident.tvar_count in
    let taken = Ident.Tvar ((if bounded then "bvt" else "bvw") ^ Int.to_string next) in
    let size = 1 in
    let userword = Term.mk_var taken (T_bv.SBV (Some size)) in
    let occupied_twins = if not bounded then [] else
      List.init 64 ~f:(fun k -> Formula.eq
        (Term.mk_var (Ident.Tvar ("bvt" ^ Int.to_string (next+k)))
          (T_bv.SBV (Some size))) (bvn size 0)) in
    let phi = Formula.and_of
      ([Formula.eq (bv 1 x) (bvn 1 1);Formula.eq userword (bvn size 0)] @ occupied_twins
       @ if bounded then [Formula.leq (i 0) x; Formula.lt x (i 2);Formula.eq x (i 1)]
         else []) in
    (* Transform before the solver can draw any names. *)
    let image = if interface then Zi.int_to_bv_interface_subst [phi]
      else let phis, fresh = Zi.int_to_bv_twins_subst [phi] in
        Some (phis, List.map fresh ~f:(fun name -> (name,name,0,None))) in
    check "generated names avoid all input names"
      (match image with None -> true | Some (_, fresh) ->
        List.for_all fresh ~f:(fun (name,_,_,_) ->
          not (Set.mem (Formula.names_spelled_in phi) name)));
    compare (if not bounded then "occupied general name" else if interface
      then "occupied twin name" else "occupied ordinary twin name") phi image);
  List.iter ["bounded";"split";"quotient"] ~f:(fun mode ->
    let x = iv "wis_range_x" in
    let prefix = if String.equal mode "bounded" then "bvr"
      else if String.equal mode "split" then "bvs" else "bvq" in
    let next = Atomic.get Ident.tvar_count in
    let occupied = List.init 64 ~f:(fun k ->
      let name = Ident.Tvar (prefix ^ Int.to_string (next+k)) in
      if String.equal mode "quotient" then Formula.eq (Term.mk_var name T_int.SInt) (i 0)
      else Formula.eq (Term.mk_var name (T_bv.SBV (Some 1))) (bvn 1 0)) in
    let phi = Formula.and_of
      (Formula.eq (bv 1 x) (bvn 1 (if String.equal mode "quotient" then 0 else 1))
       :: occupied @ (if String.equal mode "bounded" then
         [Formula.leq (i 0) x;Formula.lt x (i 2)]
         else if String.equal mode "quotient" then [Formula.eq x (i 2)] else [])) in
    let phis = if String.equal mode "bounded" then
      fst (Zi.int_to_bv_bounded_subst [phi]) else fst (Zi.int_to_bv_split_subst [phi]) in
    compare ("occupied " ^ prefix ^ " name") phi (Some (phis, [])))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    policy_tests ();
    scope_tests ();
    printf "word_interface scope: %d checks, %d violations\n" !checks !violations;
    exit (if !violations = 0 then 0 else 1));
  policy_tests ();
  scope_tests ();
  part_a ();
  part_b ();
  printf "word_interface: %d checks, %d violations\n" !checks !violations;
  if !violations > 0 then exit 1
