(* Predicate substitution keeps, per domain, the free variables of the last
   few substitution maps it was given, and builds the set of names a renamed binder
   must avoid only when it renames one.  Both are meant to change nothing: this
   test runs the substitution as it was written before (the free variables of
   every replacement recomputed at every binder, the avoid set built at every
   binder) beside the production one on random formulas and maps, from the
   same fresh-name counter, and requires the same formula and the same counter
   afterwards.  The maps' replacements mention the variables the formulas
   bind, so binders are renamed; a mutant that ignores the replacements' free
   variables is run too and must differ somewhere, or the test could not
   fail.  Then a timing comparison on one formula of deep nesting under a map
   of large replacements. *)
open Core
open Ast
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label c =
  if c then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" label)

let int = T_int.SInt
let ivars = List.init 4 ~f:(fun i -> Ident.Tvar (sprintf "pv_x%d" i))
let bvars = List.init 2 ~f:(fun i -> Ident.Tvar (sprintf "pv_b%d" i))
let preds = [ Ident.Pvar "pv_P"; Ident.Pvar "pv_Q" ]

(* the scope of a binder as it was computed before the cache *)
let old_scope ~ignore_free psub params body =
  let psub =
    List.fold params ~init:psub ~f:(fun psub (var, sort) ->
        let name = Ident.tvar_to_pvar var in
        if Term.is_bool_sort sort then
          match Map.Poly.find psub name with
          | Some ([], _) -> Map.Poly.remove psub name
          | _ -> psub
        else psub)
  in
  let term_free, bool_free =
    if ignore_free then (Set.Poly.empty, Set.Poly.empty)
    else
      Map.Poly.fold psub ~init:(Set.Poly.empty, Set.Poly.empty)
        ~f:(fun ~key:_ ~data:(formals, phi) (terms, bools) ->
          let term_free =
            Set.diff (Formula.tvs_of phi)
              (Set.Poly.of_list (List.map formals ~f:fst))
          in
          let bool_free =
            Formula.pred_sort_env_of phi
            |> Set.Poly.filter_map ~f:(fun (name, sorts) ->
                if List.is_empty sorts then Some (Ident.pvar_to_tvar name)
                else None)
          in
          let bool_formals =
            List.filter_map formals ~f:(fun (var, sort) ->
                if Term.is_bool_sort sort then Some var else None)
            |> Set.Poly.of_list
          in
          ( Set.union terms term_free,
            Set.union bools (Set.diff bool_free bool_formals) ))
  in
  let free = Set.union term_free bool_free in
  let taken =
    ref
      (Set.Poly.union_list
         [
           free;
           Term.fvs_of body;
           Set.Poly.map (Map.key_set psub) ~f:Ident.pvar_to_tvar;
           Set.Poly.of_list (List.map params ~f:fst);
         ])
  in
  let ren = ref Map.Poly.empty in
  let params =
    List.map params ~f:(fun (var, sort) ->
        if
          not
            (Set.mem term_free var
            || (Term.is_bool_sort sort && Set.mem bool_free var))
        then (var, sort)
        else
          let fresh =
            Ident.mk_fresh_tvar_avoiding ~prefix:Ident.default_tvar_prefix
              ~taken:(Set.mem !taken) ()
          in
          taken := Set.add !taken fresh;
          ren := Map.Poly.set !ren ~key:var ~data:(Term.mk_var fresh sort);
          (fresh, sort))
  in
  (params, (if Map.Poly.is_empty !ren then body else Term.subst !ren body), psub)

(* the substitution over the fragment generated below (binder-free atoms,
   quantifiers and formula lets), with [old_scope] at each binder *)
let rec old_subst ~ignore_free psub = function
  | Formula.Atom (atom, _) -> Atom.subst_preds psub atom
  | Formula.UnaryOp (op, body, info) ->
      Formula.mk_unop ~info op (old_subst ~ignore_free psub body)
  | Formula.BinaryOp (op, l, r, info) ->
      Formula.mk_binop ~info op (old_subst ~ignore_free psub l)
        (old_subst ~ignore_free psub r)
  | Formula.Bind (binder, params, body, info) ->
      let params, body, scoped =
        old_scope ~ignore_free psub params (T_bool.of_formula body)
      in
      Formula.mk_bind ~info binder params
        (old_subst ~ignore_free scoped (Formula.of_bool_term body))
  | Formula.LetFormula (var, sort, def, body, info) ->
      let def = Term.subst_preds psub def in
      let params, body, scoped =
        old_scope ~ignore_free psub [ (var, sort) ] (T_bool.of_formula body)
      in
      let var, sort = List.hd_exn params in
      Formula.mk_let_formula ~info var sort def
        (old_subst ~ignore_free scoped (Formula.of_bool_term body))
  | phi -> phi

let pick l = List.nth_exn l (Random.int (List.length l))
let ivar () = Term.mk_var (pick ivars) int

let atom () =
  match Random.int 4 with
  | 0 -> Formula.mk_atom (T_int.mk_leq (ivar ()) (ivar ()))
  | 1 -> Formula.of_bool_var (pick bvars)
  | _ ->
      Formula.mk_atom
        (Atom.mk_pvar_app (pick preds) [ int; int ] [ ivar (); ivar () ])

let rec formula d =
  if d = 0 then atom ()
  else
    match Random.int 6 with
    | 0 -> Formula.mk_and (formula (d - 1)) (formula (d - 1))
    | 1 -> Formula.mk_or (formula (d - 1)) (formula (d - 1))
    | 2 -> Formula.mk_neg (formula (d - 1))
    | 3 ->
        let n = 1 + Random.int 2 in
        let bound =
          List.init n ~f:(fun _ ->
              if Random.int 4 = 0 then (pick bvars, T_bool.SBool)
              else (pick ivars, int))
          |> List.dedup_and_sort ~compare:(fun (a, _) (b, _) ->
              Ident.tvar_compare a b)
        in
        (if Random.bool () then Formula.mk_forall else Formula.mk_exists)
          bound (formula (d - 1))
    | 4 ->
        Formula.mk_let_formula (pick ivars) int (ivar ()) (formula (d - 1))
    | _ -> atom ()

(* replacements over the formals [a0, a1] that mention the formulas' variables
   free, so that a binder of the same name must be renamed *)
let formal i = Ident.Tvar (sprintf "pv_a%d" i)

let psub () =
  let formals = [ (formal 0, int); (formal 1, int) ] in
  let body () =
    let t () =
      if Random.bool () then Term.mk_var (formal (Random.int 2)) int
      else ivar ()
    in
    Formula.mk_or
      (Formula.mk_atom (T_int.mk_leq (t ()) (t ())))
      (if Random.bool () then Formula.of_bool_var (pick bvars)
       else Formula.mk_atom (T_int.mk_leq (t ()) (t ())))
  in
  (* a predicate variable applied to variables only, the shape the free
     variables are read off directly rather than through the general sets *)
  let var_app () =
    let v () =
      if Random.bool () then Term.mk_var (formal (Random.int 2)) int
      else ivar ()
    in
    Formula.mk_atom
      (Atom.mk_pvar_app (Ident.Pvar "pv_R") [ int; int; int ] [ v (); v (); v () ])
  in
  let nullary_app name = Formula.mk_atom (Atom.mk_pvar_app name [] []) in
  let m =
    List.fold preds ~init:Map.Poly.empty ~f:(fun m p ->
        if Random.int 4 = 0 then m
        else
          let data =
            match Random.int 5 with
            | 0 ->
                (* one formal spells a variable the formulas bind, so an
                   argument naming it is bound, not free, and must not cause
                   a renaming *)
                let x = pick ivars in
                ( [ (formal 0, int); (x, int) ],
                  Formula.mk_atom
                    (Atom.mk_pvar_app (Ident.Pvar "pv_R") [ int; int; int ]
                       [ Term.mk_var x int; ivar (); Term.mk_var (formal 0) int ]) )
            | 3 -> (formals, var_app ())
            | 1 -> (formals, nullary_app (Ident.tvar_to_pvar (pick bvars)))
            | _ -> (formals, body ())
          in
          Map.Poly.set m ~key:p ~data)
  in
  (* a replacement whose Boolean formal spells the nullary predicate it
     applies, which is then not free, beside one whose nullary predicate is *)
  let m =
    if Random.int 3 = 0 then
      Map.Poly.set m ~key:(Ident.Pvar "pv_S")
        ~data:
          ( [ (List.hd_exn bvars, T_bool.SBool) ],
            nullary_app (Ident.tvar_to_pvar (pick bvars)) )
    else m
  in
  if Random.bool () then
    Map.Poly.set m
      ~key:(Ident.tvar_to_pvar (pick bvars))
      ~data:([], Formula.mk_atom (T_int.mk_leq (ivar ()) (ivar ())))
  else m

let run f =
  Atomic.set Ident.tvar_count 1000;
  let r = f () in
  (r, Atomic.get Ident.tvar_count)

let () =
  Random.init 20261021;
  let renamed = ref 0 and mutant_differs = ref 0 in
  for i = 1 to 3000 do
    let phi = formula (1 + Random.int 5) and psub = psub () in
    let r_new, c_new = run (fun () -> Formula.subst_preds psub phi) in
    let r_old, c_old = run (fun () -> old_subst ~ignore_free:false psub phi) in
    if c_old > 1000 then incr renamed;
    check
      (sprintf "case %d: same formula as the uncached substitution" i)
      (Stdlib.compare r_new r_old = 0);
    check (sprintf "case %d: same fresh-name draws" i) (c_new = c_old);
    (* the same map asked again, now from the cache *)
    let r_again, c_again = run (fun () -> Formula.subst_preds psub phi) in
    check
      (sprintf "case %d: a repeated call gives the same formula" i)
      (Stdlib.compare r_again r_old = 0 && c_again = c_old);
    let r_mut, _ = run (fun () -> old_subst ~ignore_free:true psub phi) in
    if Stdlib.compare r_mut r_old <> 0 then incr mutant_differs
  done;
  check "some binder was renamed (the cases are not vacuous)" (!renamed > 0);
  check "a mutant ignoring the replacements' free variables is told apart"
    (!mutant_differs > 0);
  printf "renamed cases %d, mutant differs on %d\n" !renamed !mutant_differs;
  (* timing: a chain of 400 nested quantifiers under a map of 40 replacements
     of 200 atoms each, the shape on which the uncached form was quadratic *)
  let big_body =
    Formula.or_of
      (List.init 200 ~f:(fun _ ->
           Formula.mk_atom
             (T_int.mk_leq
                (Term.mk_var (formal (Random.int 2)) int)
                (Term.mk_var (formal (Random.int 2)) int))))
  in
  let many =
    List.init 40 ~f:(fun i -> Ident.Pvar (sprintf "pv_R%d" i))
  in
  let psub =
    Map.Poly.of_alist_exn
      (List.map many ~f:(fun p ->
           (p, ([ (formal 0, int); (formal 1, int) ], big_body))))
  in
  let deep =
    List.fold (List.init 400 ~f:Fn.id)
      ~init:
        (Formula.mk_atom
           (Atom.mk_pvar_app (List.hd_exn many) [ int; int ]
              [ ivar (); ivar () ]))
      ~f:(fun acc i ->
        Formula.mk_forall
          [ (Ident.Tvar (sprintf "pv_deep%d" i), int) ]
          (Formula.mk_or acc
             (Formula.mk_atom
                (Atom.mk_pvar_app (pick many) [ int; int ] [ ivar (); ivar () ]))))
  in
  let t0 = Stdlib.Sys.time () in
  let (r_new, c_new) = run (fun () -> Formula.subst_preds psub deep) in
  let t1 = Stdlib.Sys.time () in
  let (r_old, c_old) = run (fun () -> old_subst ~ignore_free:false psub deep) in
  let t2 = Stdlib.Sys.time () in
  check "deep formula: same result" (Stdlib.compare r_new r_old = 0 && c_new = c_old);
  printf "deep formula: cached %.3f s, uncached %.3f s (CPU)\n"
    (t1 -. t0) (t2 -. t1);
  printf "pred_subst_free_cache: %d ok, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
