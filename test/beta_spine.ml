(* Do [Logic.Term.beta_reduction], [Logic.Term.subst] and
   [Logic.Term.subst_sharing_linear] give the same terms (structurally, every
   bound name included) and draw the same fresh names as their versions
   before the redex-free spine was handed on unrebuilt?

   The previous versions are copied below verbatim ([old_*]).  The new
   [beta_reduction] hands a term whose application spine holds no redex to
   its continuation as it is, where the old one rebuilt the spine node by
   node; [subst_sharing_linear] also builds an application whose function
   part is known to be redex-free directly.  Random terms: integer formulas
   with binders and lets, applications of variables to up to 40 arguments
   (an unknown applied to its arguments), lambdas, and redexes already in
   the term (an input that is not beta-normal); substitutions map variables
   to variables, sums, lambdas (so that an application of the variable
   becomes a redex), applications, and applications whose own spine is a
   redex.  For each case the fresh-name counter is set to one value before
   each side, and the results and the counters after are compared.  A
   mutant that treats every spine as redex-free is told apart.  A spine of
   2000 arguments is substituted at its first argument both ways and timed;
   the times are information.

     dune build test/beta_spine.exe && ./_build/default/test/beta_spine.exe *)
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

(* ---- the previous versions, verbatim ---- *)

let rec old_rename map = function
  | Var (var, info) -> (
      match Map.Poly.find map var with
      | None -> Var (var, info)
      | Some var' -> Term.mk_var var')
  | Con (_, _) as c -> c
  | App (t1, t2, info) -> App (old_rename map t1, old_rename map t2, info)
  | Bin (bind, var, sort, term, info) ->
      Bin (bind, var, sort, old_rename (Map.Poly.remove map var) term, info)
  | Let (var, sort, t1, t2, info) ->
      Let
        ( var,
          sort,
          old_rename map t1,
          old_rename (Map.Poly.remove map var) t2,
          info )
  | TyApp (term, sort, info) -> TyApp (old_rename map term, sort, info)
  | TyLam (svar, term, info) -> TyLam (svar, old_rename map term, info)

let rec old_subst ?(beta_red = true) env ?(next = Fn.id) = function
  | Var (var, info) -> (
      next @@ match Map.Poly.find env var with None -> Var (var, info) | Some t -> t)
  | Bin (bind, var, sort, term, info) ->
      let var' = Ident.mk_fresh_tvar () in
      old_subst ~beta_red env
        (old_rename (Map.Poly.singleton var var') term)
        ~next:(fun t -> next @@ Bin (bind, var', sort, t, info))
  | Let (var, sort, t1, t2, info) ->
      old_subst ~beta_red env t1 ~next:(fun t1 ->
          let var' = Ident.mk_fresh_tvar () in
          old_subst ~beta_red env
            (old_rename (Map.Poly.singleton var var') t2)
            ~next:(fun t2 -> next @@ Let (var', sort, t1, t2, info)))
  | App (t1, t2, info) ->
      old_subst ~beta_red env t1 ~next:(fun t1 ->
          old_subst ~beta_red env t2 ~next:(fun t2 ->
              (if beta_red then old_beta_reduction ~next else next)
              @@ App (t1, t2, info)))
  | TyApp (term, sort, info) ->
      old_subst ~beta_red env term ~next:(fun t -> next @@ TyApp (t, sort, info))
  | TyLam (svar, term, info) ->
      old_subst ~beta_red env term ~next:(fun t -> next @@ TyLam (svar, t, info))
  | t -> next t

and old_beta_reduction ?(next = Fn.id) = function
  | App (fn, arg, info) ->
      old_beta_reduction fn ~next:(function
        | Bin (Lambda, var, _sort, term', _) ->
            old_subst (Map.Poly.singleton var arg) term' ~next
        | t -> next @@ App (t, arg, info))
  | t -> next t

let old_subst_sharing_linear env t =
  let avoid =
    Map.Poly.fold env ~init:Set.Poly.empty ~f:(fun ~key:_ ~data acc ->
        Set.union acc (Term.fvs_of data))
  in
  let reaches env t =
    Map.Poly.existsi env ~f:(fun ~key ~data:_ -> Term.occurs_free key t)
  in
  let rec go env t =
    if Map.Poly.is_empty env then t
    else
      match t with
      | Var (var, _) -> (
          match Map.Poly.find env var with Some u -> u | None -> t)
      | Con _ -> t
      | App (t1, t2, info) ->
          let t1' = go env t1 in
          let t2' = go env t2 in
          if phys_equal t1 t1' && phys_equal t2 t2' then t
          else old_beta_reduction @@ App (t1', t2', info)
      | Bin (b, v, srt, body, info) ->
          let env = Map.Poly.remove env v in
          if Map.Poly.is_empty env then t
          else if Set.mem avoid v && reaches env body then
            let v' = Ident.mk_fresh_tvar () in
            Bin
              ( b,
                v',
                srt,
                go (Map.Poly.set env ~key:v ~data:(Term.mk_var v')) body,
                info )
          else
            let body' = go env body in
            if phys_equal body body' then t else Bin (b, v, srt, body', info)
      | Let (v, srt, t1, t2, info) ->
          let t1' = go env t1 in
          let env2 = Map.Poly.remove env v in
          if Map.Poly.is_empty env2 then
            if phys_equal t1 t1' then t else Let (v, srt, t1', t2, info)
          else if Set.mem avoid v && reaches env2 t2 then
            let v' = Ident.mk_fresh_tvar () in
            Let
              ( v',
                srt,
                t1',
                go (Map.Poly.set env2 ~key:v ~data:(Term.mk_var v')) t2,
                info )
          else
            let t2' = go env2 t2 in
            if phys_equal t1 t1' && phys_equal t2 t2' then t
            else Let (v, srt, t1', t2', info)
      | TyApp (t1, srt, info) ->
          let t1' = go env t1 in
          if phys_equal t1 t1' then t else TyApp (t1', srt, info)
      | TyLam (sv, t1, info) ->
          let t1' = go env t1 in
          if phys_equal t1 t1' then t else TyLam (sv, t1', info)
  in
  go env t

(* ---- random terms ---- *)

let int = IntTerm.SInt
let x i = Ident.Tvar (sprintf "x%d" i)
let v i = Term.mk_var (x i)

(* an unknown of arity n over integers, applied *)
let p n = Ident.Tvar (sprintf "p%d" n)
let p_sort n = Sort.mk_fun (List.init n ~f:(fun _ -> int) @ [ BoolTerm.SBool ])

let gen rng =
  let r k = Random.State.int rng k in
  let arith () =
    if r 2 = 0 then v (r 6) else Term.mk_apps (IntTerm.mk_add ()) [ v (r 6); v (r 6) ]
  in
  let lam n =
    (* \y0 .. \y(n-1). (y0 >= y(n-1)) /\ x_k >= y0, binders named like keys
       now and then so that renaming is needed *)
    let ys =
      List.init n ~f:(fun i ->
          if r 4 = 0 then x (r 6) else Ident.Tvar (sprintf "y%d" i))
    in
    let body =
      BoolTerm.and_of
        [
          ExtTerm.geq_of (Term.mk_var (List.hd_exn ys))
            (Term.mk_var (List.last_exn ys));
          ExtTerm.geq_of (v (r 6)) (Term.mk_var (List.hd_exn ys));
        ]
    in
    Term.mk_lambda (List.map ys ~f:(fun y -> (y, int))) body
  in
  let rec phi d =
    if d <= 0 then
      match r 4 with
      | 0 | 1 -> ExtTerm.geq_of (v (r 6)) (v (r 6))
      | 2 ->
          let n = 1 + r 40 in
          Term.mk_var_app (p n) (List.init n ~f:(fun _ -> arith ()))
      | _ ->
          (* a redex already in the input *)
          let n = 1 + r 3 in
          Term.mk_apps (lam n) (List.init n ~f:(fun _ -> arith ()))
    else
      match r 7 with
      | 0 -> BoolTerm.and_of [ phi (d - 1); phi (d - 1) ]
      | 1 -> BoolTerm.or_of [ phi (d - 1); phi (d - 1) ]
      | 2 -> BoolTerm.forall [ (x (r 6), int) ] (phi (d - 1))
      | 3 -> BoolTerm.exists [ (x (r 6), int) ] (phi (d - 1))
      | 4 -> Term.mk_let (x (r 6)) int (arith ()) (phi (d - 1))
      | _ -> phi 0
  in
  let sub =
    List.init (1 + r 3) ~f:(fun _ ->
        match r 5 with
        | 0 | 1 -> (x (r 6), arith ())
        | 2 ->
            (* an unknown replaced by a lambda: its applications become
               redexes *)
            let n = 1 + r 40 in
            (p n, lam n)
        | 3 ->
            (* an unknown replaced by an unknown applied to a prefix *)
            let n = 2 + r 39 in
            let k = 1 + r (n - 1) in
            let q = Ident.Tvar (sprintf "q%d" n) in
            (p n, Term.mk_var_app q (List.init k ~f:(fun _ -> arith ())))
        | _ ->
            (* an unknown replaced by a term whose spine is a redex *)
            let n = 2 + r 39 in
            ( p n,
              Term.mk_app
                (Term.mk_lambda [ (Ident.Tvar "z", p_sort n) ] (Term.mk_var (Ident.Tvar "z")))
                (lam n) ))
    |> Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
  in
  (phi (2 + r 5), sub)

(* The counter starts above every name drawn so far, so no fresh draw can
   spell a generated name the input already holds: since substitution skips
   such spellings (a capture-avoidance fix later than the [old_*] copies),
   the old and new functions are compared only where neither skips, and
   there they must draw alike. *)
let same name f_old f_new =
  let c0 = Int.max 1_000_000 (Atomic.get Ident.tvar_count) + Random.int 1000 in
  Atomic.set Ident.tvar_count c0;
  let a = f_old () in
  let ca = Atomic.get Ident.tvar_count in
  Atomic.set Ident.tvar_count c0;
  let b = f_new () in
  let cb = Atomic.get Ident.tvar_count in
  check (name ^ ": same term") (Stdlib.( = ) a b);
  check (name ^ ": same fresh-name draws") (ca = cb);
  Stdlib.( = ) a b

(* the mutant: every spine taken as redex-free *)
let mutant_beta t = t

let () =
  let rng = Random.State.make [| 17 |] in
  let mutant_caught = ref 0 in
  let redexes = ref 0 in
  for i = 1 to 20000 do
    let phi, sub = gen rng in
    ignore
      (same (sprintf "case %d subst" i)
         (fun () -> old_subst sub phi)
         (fun () -> Term.subst sub phi));
    ignore
      (same (sprintf "case %d subst_sharing_linear" i)
         (fun () -> old_subst_sharing_linear sub phi)
         (fun () -> Term.subst_sharing_linear sub phi));
    ignore
      (same (sprintf "case %d beta_reduction" i)
         (fun () -> old_beta_reduction phi)
         (fun () -> Term.beta_reduction phi));
    (* the reduction of the substituted term's top application, the shape
       [subst_sharing] builds *)
    let t = Term.subst ~beta_red:false sub phi in
    let reduced =
      same (sprintf "case %d beta_reduction after unreduced subst" i)
        (fun () -> old_beta_reduction t)
        (fun () -> Term.beta_reduction t)
    in
    ignore reduced;
    Atomic.set Ident.tvar_count 2_000_000;
    let o = old_beta_reduction t in
    if not (Stdlib.( = ) o t) then (
      incr redexes;
      if not (Stdlib.( = ) o (mutant_beta t)) then incr mutant_caught)
  done;
  check "the redex-free mutant is told apart" (!mutant_caught > 0);
  printf "inputs whose top reduction changes them: %d; mutant caught on %d\n"
    !redexes !mutant_caught;
  (* a spine of 2000 arguments substituted at its first argument *)
  let n = 2000 in
  let big = Term.mk_var_app (p n) (List.init n ~f:(fun i -> v (i % 6))) in
  let sub = Map.Poly.singleton (x 0) (v 7) in
  let t0 = Time_ns.now () in
  let a = old_subst_sharing_linear sub big in
  let t1 = Time_ns.now () in
  let b = Term.subst_sharing_linear sub big in
  let t2 = Time_ns.now () in
  let c = old_subst sub big in
  let t3 = Time_ns.now () in
  let d = Term.subst sub big in
  let t4 = Time_ns.now () in
  check "spine 2000: subst_sharing_linear same" (Stdlib.( = ) a b);
  check "spine 2000: subst same" (Stdlib.( = ) c d);
  let s t1 t0 = Time_ns.Span.to_sec (Time_ns.diff t1 t0) in
  printf
    "spine of %d arguments: subst_sharing_linear old %.3f s new %.3f s; subst \
     old %.3f s new %.3f s\n"
    n (s t1 t0) (s t2 t1) (s t3 t2) (s t4 t3);
  printf "beta_spine: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
