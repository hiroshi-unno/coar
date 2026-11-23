(* Does [Logic.Term.subst] give the same term (structurally, every bound name
   included, and with the same physical sharing: which nodes of the result
   are one node) and move the fresh-name counter to the same value with its
   many-argument reduction ([Term.multi_beta], on by default) as with the
   one-argument steps it stands in for (the switch off)?

   Random cases: a formula of applications of unknowns to up to 30 arguments
   under quantifiers and lets, with a substitution sending unknowns to
   lambdas whose bodies hold quantifiers, lets, inner lambdas left after the
   parameters, redexes, parameter names repeated or equal to inner binders or
   to the formula's variables; arguments are sometimes quantified terms or
   mention a substituted variable (where the plan must decline); unknowns are
   applied to fewer or more arguments than the lambda has.  The fresh-name
   counter is set to one value before each side.  Some cases run inside a
   fresh-name replay, where the plan must decline and the two sides must still
   agree.  Two mutants -- a draw count one short, and the reduction taken
   without the distinctness test -- are told apart, and an application of a
   lambda of 200 parameters with a body of about 2,000 nodes is timed both
   ways (the times are information).

     dune build test/multi_beta_subst.exe && ./_build/default/test/multi_beta_subst.exe *)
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
let x i = Ident.Tvar (sprintf "x%d" i)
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

let run_both ~replay f =
  let c0 = 1_000_000 + Random.int 1000 in
  let side on =
    Atomic.set Term.multi_beta on;
    Atomic.set Ident.tvar_count c0;
    let t =
      if replay then Ident.with_replayed_fresh_names ~scope:"#rpl" f else f ()
    in
    (t, Atomic.get Ident.tvar_count)
  in
  let a = side false in
  let b = side true in
  Atomic.set Term.multi_beta true;
  (a, b)

let () =
  let rng = Random.State.make [| 29 |] in
  for i = 1 to 20000 do
    let phi, sub = gen rng in
    let replay = i % 10 = 0 in
    let (ta, ca), (tb, cb) = run_both ~replay (fun () -> Term.subst sub phi) in
    check (sprintf "case %d: same term" i) (Stdlib.( = ) ta tb);
    check
      (sprintf "case %d: same sharing" i)
      (Stdlib.( = ) (sharing ta) (sharing tb));
    check (sprintf "case %d: same fresh-name draws" i) (ca = cb)
  done;
  (* mutant 1: a skip one short is a different counter; the check above is
     what would see it, so show that the reduction does draw what it skips:
     a lambda of three parameters over a quantified body *)
  let l =
    Term.mk_lambda
      [ (Ident.Tvar "a", int); (Ident.Tvar "b", int); (Ident.Tvar "c", int) ]
      (Term.mk_bind Forall (Ident.Tvar "w") int
         (ExtTerm.geq_of
            (Term.mk_var (Ident.Tvar "a"))
            (Term.mk_var (Ident.Tvar "w"))))
  in
  let app = Term.mk_var_app (Ident.Tvar "q") [ v 1; v 2; v 3 ] in
  let sub = Map.Poly.singleton (Ident.Tvar "q") l in
  let (_, ca), (_, cb) =
    run_both ~replay:false (fun () -> Term.subst sub app)
  in
  (* one-argument steps: step 1 draws b, c, w; step 2 c, w; step 3 w *)
  check "three-parameter lambda: same draws both ways" (ca = cb);
  let c0 = Atomic.get Ident.tvar_count in
  Atomic.set Term.multi_beta true;
  ignore (Term.subst sub app : term);
  check "three-parameter lambda: six draws"
    (Atomic.get Ident.tvar_count - c0 = 6);
  (* mutant 2: the reduction without the distinctness test.  With parameters
     [a, a], the one-argument steps give the inner [a] the second argument;
     a simultaneous map holding both would keep only one of them *)
  let l2 =
    Term.mk_lambda
      [ (Ident.Tvar "a", int); (Ident.Tvar "a", int) ]
      (ExtTerm.geq_of (Term.mk_var (Ident.Tvar "a")) (v 0))
  in
  let app2 = Term.mk_var_app (Ident.Tvar "q") [ v 1; v 2 ] in
  let sub2 = Map.Poly.singleton (Ident.Tvar "q") l2 in
  let (ta, _), (tb, _) =
    run_both ~replay:false (fun () -> Term.subst sub2 app2)
  in
  let mutant =
    Term.subst
      (Map.Poly.singleton (Ident.Tvar "a") (v 1))
      (ExtTerm.geq_of (Term.mk_var (Ident.Tvar "a")) (v 0))
  in
  check "repeated parameter: same term" (Stdlib.( = ) ta tb);
  check "repeated parameter: the mutant is told apart"
    (not (Stdlib.( = ) ta mutant));
  (* timing: 200 parameters, a body with nested quantifiers *)
  let n = 200 in
  let ys = List.init n ~f:(fun i -> Ident.Tvar (sprintf "y%d" i)) in
  let rec body d =
    if d = 0 then
      BoolTerm.and_of
        (List.init 10 ~f:(fun i ->
             ExtTerm.geq_of
               (Term.mk_var (List.nth_exn ys (i * 7 % n)))
               (Term.mk_var (List.nth_exn ys (i * 13 % n)))))
    else
      Term.mk_bind Forall
        (Ident.Tvar (sprintf "w%d" d))
        int
        (BoolTerm.and_of [ body (d - 1); body (d - 1) ])
  in
  let big = Term.mk_lambda (List.map ys ~f:(fun y -> (y, int))) (body 4) in
  let app =
    Term.mk_var_app (Ident.Tvar "q") (List.init n ~f:(fun i -> v (i % 6)))
  in
  let sub = Map.Poly.singleton (Ident.Tvar "q") big in
  let time on =
    Atomic.set Term.multi_beta on;
    Atomic.set Ident.tvar_count 5_000_000;
    let t0 = Time_ns.now () in
    let t = Term.subst sub app in
    let dt = Time_ns.Span.to_sec (Time_ns.diff (Time_ns.now ()) t0) in
    (t, Atomic.get Ident.tvar_count, dt)
  in
  let a, ca, da = time false in
  let b, cb, db = time true in
  Atomic.set Term.multi_beta true;
  check "200 parameters: same term" (Stdlib.( = ) a b);
  check "200 parameters: same sharing" (Stdlib.( = ) (sharing a) (sharing b));
  check "200 parameters: same draws" (ca = cb);
  printf
    "200 parameters, body of %d nodes: one-argument steps %.3f s, at once %.3f s\n"
    (Term.ast_size big) da db;
  printf "reductions taken at once: %d\n" (Atomic.get Term.multi_beta_taken);
  check "some reductions were taken at once"
    (Atomic.get Term.multi_beta_taken > 0);
  printf "multi_beta_subst: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
