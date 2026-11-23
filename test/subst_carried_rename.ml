(* Is [Logic.Term.subst], which carries the renaming of the binders it passes
   down as a map applied at each variable, the substitution that renames each
   binder's whole body before entering it -- the same term, with the same
   fresh names drawn in the same order?

   The reference below is that earlier substitution, written out here.  Both
   run inside [Ident.with_replayed_fresh_names] with one scope, so equal
   draw sequences give equal names; the results are compared structurally and
   the number of names each drew is compared too.  Inputs: random terms over
   a few variable names with lambdas, quantifiers, [let]s and applications of
   lambdas (redexes, some nested), substituted by maps whose terms mention the
   names the inputs bind (the capture case); and the Houdini pre-pass's shape,
   an n-parameter lambda over a conjunction with a quantifier applied to n
   arguments, for n up to 40. *)
open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let int = IntTerm.SInt
let tv name = Ident.Tvar name
let v name = Term.mk_var (tv name)

(* the reference: rename the body, then substitute into it *)
let rec ref_subst env ?(next = Fn.id) = function
  | Var (var, info) -> (
      next
      @@ match Map.Poly.find env var with None -> Var (var, info) | Some t -> t)
  | Bin (bind, var, sort, term, info) ->
      let var' = Ident.mk_fresh_tvar () in
      ref_subst env
        (Term.rename (Map.Poly.singleton var var') term)
        ~next:(fun t -> next @@ Bin (bind, var', sort, t, info))
  | Let (var, sort, t1, t2, info) ->
      ref_subst env t1 ~next:(fun t1 ->
          let var' = Ident.mk_fresh_tvar () in
          ref_subst env
            (Term.rename (Map.Poly.singleton var var') t2)
            ~next:(fun t2 -> next @@ Let (var', sort, t1, t2, info)))
  | App (t1, t2, info) ->
      ref_subst env t1 ~next:(fun t1 ->
          ref_subst env t2 ~next:(fun t2 -> ref_beta ~next @@ App (t1, t2, info)))
  | TyApp (term, sort, info) ->
      ref_subst env term ~next:(fun t -> next @@ TyApp (t, sort, info))
  | TyLam (svar, term, info) ->
      ref_subst env term ~next:(fun t -> next @@ TyLam (svar, t, info))
  | t -> next t

and ref_beta ~next t =
  let rec redex_free = function
    | App (Bin (Lambda, _, _, _, _), _, _) -> false
    | App (fn, _, _) -> redex_free fn
    | _ -> true
  in
  if redex_free t then next t else ref_spine ~next t

and ref_spine ~next = function
  | App (fn, arg, info) ->
      ref_spine fn ~next:(function
        | Bin (Lambda, var, _, term', _) ->
            ref_subst (Map.Poly.singleton var arg) term' ~next
        | t -> next @@ App (t, arg, info))
  | t -> next t

let scope = Ident.fresh_replay_scope ()

let run f =
  Ident.with_replayed_fresh_names ~scope (fun () ->
      let r = f () in
      (r, Option.value_map (Ident.replay_position ()) ~default:(-1) ~f:snd))

(* how many cases drew a name, and how many reduced a redex or substituted,
   so that a run where neither happened is seen to be vacuous *)
let drew = ref 0
let changed = ref 0

let agrees name env t =
  let r1, n1 = run (fun () -> ref_subst env t) in
  let r2, n2 = run (fun () -> Term.subst env t) in
  if n1 > 0 then incr drew;
  if not (Stdlib.( = ) r1 t) then incr changed;
  check (name ^ ": same term") (Stdlib.( = ) r1 r2);
  check (name ^ ": same draws") (n1 = n2)

let names = [| "x"; "y"; "z"; "w" |]

let rec gen rnd depth =
  let pick () = names.(Random.State.int rnd (Array.length names)) in
  if depth = 0 then
    match Random.State.int rnd 3 with
    | 0 -> ExtTerm.zero ()
    | _ -> v (pick ())
  else
    match Random.State.int rnd 7 with
    | 0 -> ExtTerm.geq_of (gen rnd (depth - 1)) (gen rnd (depth - 1))
    | 1 -> IntTerm.sum [ gen rnd (depth - 1); gen rnd (depth - 1) ]
    | 2 -> BoolTerm.forall [ (tv (pick ()), int) ] (gen rnd (depth - 1))
    | 3 ->
        Term.mk_apps
          (Term.mk_lambda
             [ (tv (pick ()), int); (tv (pick ()), int) ]
             (gen rnd (depth - 1)))
          [ gen rnd (depth - 1); gen rnd (depth - 1) ]
    | 4 -> Let (tv (pick ()), int, gen rnd (depth - 1), gen rnd (depth - 1), Dummy)
    | 5 -> BoolTerm.and_of [ gen rnd (depth - 1); gen rnd (depth - 1) ]
    | _ -> v (pick ())

let () =
  let rnd = Random.State.make [| 20261028 |] in
  for i = 1 to 3000 do
    let t = gen rnd (1 + Random.State.int rnd 5) in
    let env =
      Map.Poly.of_alist_exn
        (List.filter_map (Array.to_list names) ~f:(fun x ->
             if Random.State.bool rnd then Some (tv x, gen rnd 2) else None))
    in
    agrees (sprintf "random %d" i) env t
  done;
  (* the pre-pass's shape: P := lambda x1..xn. x1 >= 0 /\ forall j. x1 >= j + xn,
     applied to n arguments that mention j and the parameters' names *)
  List.iter [ 1; 2; 5; 17; 40 ] ~f:(fun n ->
      let xs = List.init n ~f:(fun i -> sprintf "x%d" (i + 1)) in
      let body =
        BoolTerm.and_of
          [
            ExtTerm.geq_of (v "x1") (ExtTerm.zero ());
            BoolTerm.forall [ (tv "j", int) ]
              (ExtTerm.geq_of (v "x1")
                 (IntTerm.sum [ v "j"; v (List.last_exn xs) ]));
          ]
      in
      let lam = Term.mk_lambda (List.map xs ~f:(fun x -> (tv x, int))) body in
      let args =
        List.mapi xs ~f:(fun i _ ->
            if i % 3 = 0 then v "j"
            else if i % 3 = 1 then v (sprintf "x%d" (n - i))
            else IntTerm.sum [ v "a"; v "x1" ])
      in
      let papp = Term.mk_apps (v "P") args in
      agrees (sprintf "houdini head, n = %d" n)
        (Map.Poly.singleton (tv "P") lam)
        papp);
  (* with SUBST_TIMING=1, the processor time of both substitutions on the
     pre-pass's head shape, n = 20, 40, 80 (an instrument, not a check) *)
  (match Sys.getenv "SUBST_TIMING" with
  | Some "1" ->
      List.iter [ 20; 40; 80 ] ~f:(fun n ->
          let xs = List.init n ~f:(fun i -> sprintf "x%d" (i + 1)) in
          let body =
            BoolTerm.and_of
              (List.map xs ~f:(fun x -> ExtTerm.geq_of (v x) (ExtTerm.zero ())))
          in
          let lam = Term.mk_lambda (List.map xs ~f:(fun x -> (tv x, int))) body in
          let papp =
            Term.mk_apps (v "P") (List.mapi xs ~f:(fun i _ -> v (sprintf "a%d" i)))
          in
          let env = Map.Poly.singleton (tv "P") lam in
          let time f =
            let t0 = Stdlib.Sys.time () in
            for _ = 1 to 50 do
              ignore (run f : term * int)
            done;
            (Stdlib.Sys.time () -. t0) /. 50. *. 1000.
          in
          let r = time (fun () -> ref_subst env papp) in
          let c = time (fun () -> Term.subst env papp) in
          printf "timing n = %d: reference %.3f ms, carried %.3f ms\n" n r c)
  | _ -> ());
  printf "subst_carried_rename: %d ok, %d violations (%d cases drew names, %d changed the term)\n"
    !ok !bad !drew !changed;
  if !bad > 0 then exit 1
