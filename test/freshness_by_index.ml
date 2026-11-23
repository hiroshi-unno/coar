(* Does [Logic.Term.freshness_by_index] (the census by the largest generated
   number, with its per-term memo) leave every substitution's result and its
   fresh-name draws exactly as the full name set does (the switch off, the
   default)?

   Random cases from [multi_beta_subst]'s generator, with two of the six
   formula variables spelled as generated names a few numbers above the
   counter both sides start from ([#tvar<c0+3>], [#tvar<c0+6>]), so that the
   unprefixed draws reach them and the number alone cannot decide those draws:
   the full set must be asked and the name skipped.  Each case runs [subst],
   [subst_up_to_bound_names], [subst_rename_on_capture], [subst_sharing_linear]
   and [refresh] with the switch off and on, from the same counter, and
   compares the term (every bound name included), its node sharing and the
   counter after.  One case in ten runs inside a fresh-name replay.  The same
   substitution map is used for several cases, so the memo answers for terms
   it has seen.  A mutant -- a draw returned without asking the set when the
   number does not decide it -- is shown to capture: on a lambda whose bound
   variable is renamed to the next draw, with that next name spelled free in
   the body.

     dune build test/freshness_by_index.exe && ./_build/default/test/freshness_by_index.exe *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let int = IntTerm.SInt

(* the counter both sides start from, and names spelled like generated ones
   at and above it: [x 4] and [x 5] are such names, so a census that misses
   them would draw one of them for a bound variable and capture *)
let c0 = 1_000_000

let x i =
  if i >= 4 then
    Ident.Tvar (sprintf "%s%d" Ident.default_tvar_prefix (c0 + (3 * (i - 3))))
  else Ident.Tvar (sprintf "x%d" i)

let v i = Term.mk_var (x i)

let gen rng =
  let r k = Random.State.int rng k in
  let arith () =
    if r 2 = 0 then v (r 6)
    else Term.mk_apps (IntTerm.mk_add ()) [ v (r 6); v (r 6) ]
  in
  (* a lambda of n parameters; [names] the parameters' names *)
  let lam n =
    let ys =
      List.init n ~f:(fun i ->
          match r 8 with
          | 0 -> x (r 6) (* a name the formula also uses *)
          | 1 -> Ident.Tvar (sprintf "y%d" (r (max 1 n))) (* maybe repeated *)
          | _ -> Ident.Tvar (sprintf "y%d" i))
    in
    let yv () = Term.mk_var (List.nth_exn ys (r n)) in
    let rec body d =
      if d <= 0 then
        match r 5 with
        | 0 | 1 -> ExtTerm.geq_of (yv ()) (yv ())
        | 2 -> ExtTerm.geq_of (v (r 6)) (yv ())
        | 3 ->
            (* an application of an unknown free in the lambda *)
            Term.mk_var_app (Ident.Tvar "f") [ yv (); yv () ]
        | _ ->
            (* a redex in the body: the plan must decline *)
            if r 4 = 0 then
              Term.mk_apps
                (Term.mk_lambda
                   [ (Ident.Tvar "z", int) ]
                   (ExtTerm.geq_of (Term.mk_var (Ident.Tvar "z")) (yv ())))
                [ yv () ]
            else ExtTerm.geq_of (yv ()) (v (r 6))
      else
        match r 7 with
        | 0 -> BoolTerm.and_of [ body (d - 1); body (d - 1) ]
        | 1 -> BoolTerm.or_of [ body (d - 1); body (d - 1) ]
        | 2 ->
            (* an inner binder, sometimes named like a parameter *)
            let z = if r 2 = 0 then List.nth_exn ys (r n) else Ident.Tvar "w" in
            Term.mk_bind Forall z int (body (d - 1))
        | 3 -> Term.mk_bind Exists (Ident.Tvar "w") int (body (d - 1))
        | 4 ->
            let z = if r 2 = 0 then List.nth_exn ys (r n) else Ident.Tvar "u" in
            Term.mk_let z int (yv ()) (body (d - 1))
        | _ -> body 0
    in
    let b = body (r 4) in
    (* now and then a further lambda after the parameters, as a curried
       definition would have *)
    let b =
      if r 6 = 0 then Term.mk_lambda [ (Ident.Tvar "extra", int) ] b else b
    in
    Term.mk_lambda (List.map ys ~f:(fun y -> (y, int))) b
  in
  let arg () =
    match r 12 with
    | 0 -> BoolTerm.forall [ (x 1, int) ] (ExtTerm.geq_of (v 1) (v 2))
    | 1 -> Term.mk_var (Ident.Tvar "p3") (* a substituted variable *)
    | _ -> arith ()
  in
  let p n = Ident.Tvar (sprintf "p%d" n) in
  let rec phi d =
    if d <= 0 then
      match r 3 with
      | 0 -> ExtTerm.geq_of (v (r 6)) (v (r 6))
      | _ ->
          let n = 1 + r 30 in
          (* applied to its arity, fewer or more *)
          let m = max 0 (n + r 5 - 2) in
          Term.mk_var_app (p n) (List.init m ~f:(fun _ -> arg ()))
    else
      match r 6 with
      | 0 -> BoolTerm.and_of [ phi (d - 1); phi (d - 1) ]
      | 1 -> BoolTerm.or_of [ phi (d - 1); phi (d - 1) ]
      | 2 -> Term.mk_bind Forall (x (r 6)) int (phi (d - 1))
      | 3 -> Term.mk_let (x (r 6)) int (arith ()) (phi (d - 1))
      | _ -> phi 0
  in
  let sub =
    List.init
      (1 + r 4)
      ~f:(fun _ ->
        let n = 1 + r 30 in
        if r 6 = 0 then (p n, arith ()) else (p n, lam n))
    |> List.cons (Ident.Tvar "p3", lam 3)
    |> Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
  in
  (phi (2 + r 4), sub)

(* the sharing of [t]: its nodes in preorder as a tree, each either new or
   the preorder number of the physically equal node met first *)
let sharing t =
  let seen = Stdlib.Hashtbl.create 1024 in
  let n = ref 0 in
  let out = ref [] in
  let rec go t =
    let h = Stdlib.Hashtbl.hash_param 30 60 t in
    let bucket = Option.value ~default:[] (Stdlib.Hashtbl.find_opt seen h) in
    match List.find bucket ~f:(fun (u, _) -> phys_equal u t) with
    | Some (_, k) -> out := k :: !out
    | None -> (
        Stdlib.Hashtbl.replace seen h ((t, !n) :: bucket);
        out := -1 :: !out;
        incr n;
        match t with
        | Var _ | Con _ -> ()
        | App (a, b, _) | Let (_, _, a, b, _) ->
            go a;
            go b
        | Bin (_, _, _, a, _) | TyApp (a, _, _) | TyLam (_, a, _) -> go a)
  in
  go t;
  List.rev !out

let both ~replay f =
  let side on =
    Atomic.set Term.freshness_by_index on;
    Atomic.set Ident.tvar_count c0;
    let t =
      if replay then Ident.with_replayed_fresh_names ~scope:"#rpl" f else f ()
    in
    (t, Atomic.get Ident.tvar_count)
  in
  let a = side false in
  let b = side true in
  Atomic.set Term.freshness_by_index false;
  (a, b)

let () =
  let rng = Random.State.make [| 31 |] in
  let reached = ref 0 in
  let last_sub = ref None in
  for i = 1 to 6000 do
    let phi, sub = gen rng in
    (* every third case reuses the previous map, physically *)
    let sub = match !last_sub with Some s when i % 3 <> 0 -> s | _ -> sub in
    last_sub := Some sub;
    let replay = i % 10 = 0 in
    let cases =
      [
        ("subst", fun () -> Term.subst sub phi);
        ( "subst of a subst result",
          (* the second substitution reads the bound the first recorded for
             its result *)
          fun () ->
            Term.subst (Map.Poly.singleton (x 0) (v 4)) (Term.subst sub phi) );
        ( "subst_up_to_bound_names",
          fun () -> Term.subst_up_to_bound_names sub phi );
        ( "subst_rename_on_capture",
          fun () -> Term.subst_rename_on_capture sub phi );
        ("subst_sharing_linear", fun () -> Term.subst_sharing_linear sub phi);
        ( "refresh",
          fun () ->
            let senv =
              Map.Poly.of_alist_reduce
                ~f:(fun a _ -> a)
                (List.init 6 ~f:(fun k -> (x k, int)))
            in
            snd (Term.refresh (senv, phi)) );
      ]
    in
    List.iter cases ~f:(fun (name, f) ->
        let (ta, ca), (tb, cb) = both ~replay f in
        if ca > c0 + 3 then incr reached;
        check (sprintf "case %d %s: same term" i name) (Stdlib.( = ) ta tb);
        check
          (sprintf "case %d %s: same sharing" i name)
          (Stdlib.( = ) (sharing ta) (sharing tb));
        check (sprintf "case %d %s: same draws" i name) (ca = cb))
  done;
  printf "runs whose draws reached a spelled generated name: %d\n" !reached;
  check "draws reached the spelled names" (!reached > 0);
  (* the mutant: [\y. y >= #tvar<c0>] substituted for [q] in [q 1] with the
     counter at [c0]: the binder-free body needs no draw, so put the binder
     under a quantifier, [\y. forall w. w >= y /\ #tvar<c0> >= 0]; the one
     draw for [w] must skip [#tvar<c0>].  A census that returned the draw
     unasked would bind the free [#tvar<c0>] *)
  let spelled = Ident.Tvar (sprintf "%s%d" Ident.default_tvar_prefix c0) in
  let lam =
    Term.mk_lambda
      [ (Ident.Tvar "y", int) ]
      (Term.mk_bind Forall (Ident.Tvar "w") int
         (BoolTerm.and_of
            [
              ExtTerm.geq_of
                (Term.mk_var (Ident.Tvar "w"))
                (Term.mk_var (Ident.Tvar "y"));
              ExtTerm.geq_of (Term.mk_var spelled)
                (Term.mk_var (Ident.Tvar "y"));
            ]))
  in
  let app = Term.mk_var_app (Ident.Tvar "q") [ v 1 ] in
  let sub = Map.Poly.singleton (Ident.Tvar "q") lam in
  let (ta, _), (tb, _) = both ~replay:false (fun () -> Term.subst sub app) in
  check "mutant shape: same term both ways" (Stdlib.( = ) ta tb);
  check "mutant shape: the spelled name stays free"
    (Set.mem (Term.fvs_of tb) spelled);
  Atomic.set Ident.tvar_count c0;
  let unasked = Ident.mk_fresh_tvar () in
  check "mutant shape: an unasked draw would be the spelled name"
    (Stdlib.( = ) unasked spelled);
  (* the memo keeps a bound for a term built just before its census across
     a promotion and a compaction: a term of more than 64 nodes, fresh in
     the minor heap, is read once, then moved by the collector, then looked
     up.  A memo hashed by address loses the entry at the move (the lookup
     hashes the new address), so every later census reads the term again;
     the check fails on that hash. *)
  let kept = ref 0 in
  for k = 1 to 50 do
    let t =
      BoolTerm.and_of
        (List.init 40 ~f:(fun i ->
             ExtTerm.geq_of (v ((i + k) % 6)) (v ((i * k) % 6))))
    in
    let n = Term.largest_generated_index t in
    Gc.full_major ();
    if k % 10 = 0 then Gc.compact ();
    match Term.largest_index_remembered t with
    | Some m when m = n -> incr kept
    | _ -> ()
  done;
  printf "memo entries kept across collection: %d of 50\n" !kept;
  check "memo keeps entries across collection" (!kept = 50);
  printf "%s\n" (Term.census_report ());
  printf "freshness_by_index: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
