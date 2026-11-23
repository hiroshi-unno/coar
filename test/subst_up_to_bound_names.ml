(* Does [Logic.Term.subst_up_to_bound_names] return what [Logic.Term.subst]
   returns, up to the names of bound variables, on the shape constraint
   generation gives it: a template instantiated at an atom's arguments, whose
   holes are applied to those arguments, and a map from each hole to a lambda
   over the hole's parameters?

   Cases, each compared against [Logic.Term.subst]:
   (a) closed bodies only (qualifiers decided by the truth table: a body over
       selector variables), no binder anywhere: the same term;
   (b) a body that reads its parameters (a qualifier kept symbolic) beside
       closed ones: the same term;
   (c) a nullary hole: the same term;
   (d) an application built in two steps beside a type application, and a
       bare partial application of a closed hole: alpha-equivalent (the rest
       of the reduction is [subst]'s, which renames the remaining binders);
   (e) a binder in the instantiated template (a quantified disjunct) and one
       inside a closed body: alpha-equivalent;
   (f) an over-application of a closed hole: the same term;
   (g) an open body with a binder applied to an argument that mentions the
       binder's name free: alpha-equivalent, the argument's name left free;
   (h) open bodies only, under a binder of the template: alpha-equivalent.
   Every case also holds [Logic.Term.subst_up_to_bound_names_linear] to
   alpha-equivalence with [subst].
   Then one celled-sized instance is timed both ways and printed; the times
   are information, not a check. *)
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
let v name = Term.mk_var (Ident.Tvar name)
let geq0 k = ExtTerm.geq_of (v k) (ExtTerm.zero ())
let leq0 k = ExtTerm.leq_of (v k) (ExtTerm.zero ())

(* alpha-equivalence: bound names may differ, free names may not *)
let rec alpha env t1 t2 =
  match (t1, t2) with
  | Var (x, _), Var (y, _) -> (
      match List.Assoc.find env ~equal:Ident.tvar_equal x with
      | Some y' -> Ident.tvar_equal y y'
      | None ->
          (not (List.exists env ~f:(fun (_, y') -> Ident.tvar_equal y y')))
          && Ident.tvar_equal x y)
  | Con (s1, _), Con (s2, _) -> Stdlib.( = ) s1 s2
  | App (a1, b1, _), App (a2, b2, _) -> alpha env a1 a2 && alpha env b1 b2
  | Bin (k1, x, s1, b1, _), Bin (k2, y, s2, b2, _) ->
      Stdlib.( = ) k1 k2 && Stdlib.( = ) s1 s2 && alpha ((x, y) :: env) b1 b2
  | Let (x, s1, a1, b1, _), Let (y, s2, a2, b2, _) ->
      Stdlib.( = ) s1 s2 && alpha env a1 a2 && alpha ((x, y) :: env) b1 b2
  | TyApp (a1, s1, _), TyApp (a2, s2, _) -> Stdlib.( = ) s1 s2 && alpha env a1 a2
  | TyLam (v1, a1, _), TyLam (v2, a2, _) -> Stdlib.( = ) v1 v2 && alpha env a1 a2
  | _ -> false

let params n = List.init n ~f:(fun i -> (Ident.Tvar (sprintf "x%d" i), int))

(* a hole whose body is the conjunction of [q] decided qualifiers *)
let closed_hole ~n ~q ~tag =
  Term.mk_lambda (params n)
  @@ BoolTerm.and_of
       (List.init q ~f:(fun j ->
            let k = sprintf "#k_%s_%d" tag j in
            if j % 2 = 0 then geq0 k else leq0 k))

(* a hole whose body reads parameter 0 and 1, as a symbolic qualifier does *)
let open_hole ~n ~tag =
  let k = sprintf "#k_%s" tag in
  Term.mk_lambda (params n)
  @@ BoolTerm.imply_of
       (ExtTerm.gt_of (v k) (ExtTerm.zero ()))
       (ExtTerm.geq_of (v "x0") (v "x1"))

let args n = List.init n ~f:(fun i -> if i % 3 = 0 then v (sprintf "a%d" i) else ExtTerm.mk_int (Z.of_int i))

(* the instantiated template: a disjunction of conjunctions of hole
   applications, as [cgen_from_ppapp] has after substituting the template *)
let template ~holes ~n ~disjuncts =
  BoolTerm.or_of
    (List.init disjuncts ~f:(fun d ->
         BoolTerm.and_of
           (List.map holes ~f:(fun h ->
                Term.mk_apps (v (sprintf "%s" h)) (args n))
           @ [ ExtTerm.geq_of (v (sprintf "a%d" (3 * d))) (ExtTerm.zero ()) ])))

let env_of l = Map.Poly.of_alist_exn (List.map l ~f:(fun (h, t) -> (Ident.Tvar h, t)))

(* [subst_up_to_bound_names_linear] is held to alpha-equivalence with [subst]
   in every case: it renames only a binder that could capture, so where
   [subst] renames it keeps the name *)
let linear name env t =
  let old = Term.subst env t
  and lin = Term.subst_up_to_bound_names_linear env t in
  check (name ^ ": linear alpha-equivalent") (alpha [] old lin)

let same name env t =
  let old = Term.subst env t and fast = Term.subst_up_to_bound_names env t in
  check (name ^ ": the same term") (Stdlib.( = ) old fast);
  linear name env t

let alpha_eq name env t =
  let old = Term.subst env t and fast = Term.subst_up_to_bound_names env t in
  check (name ^ ": alpha-equivalent") (alpha [] old fast);
  linear name env t

(* Independent finite Boolean semantics: these controls do not use another
   substitution implementation as their oracle. *)
let rec eval_bool env = function
  | Var (x, _) -> Map.Poly.find_exn env x
  | Con (BoolTerm.True, _) -> true
  | Con (BoolTerm.False, _) -> false
  | Bin (Exists, x, BoolTerm.SBool, body, _) ->
      eval_bool (Map.Poly.set env ~key:x ~data:false) body
      || eval_bool (Map.Poly.set env ~key:x ~data:true) body
  | Let (x, BoolTerm.SBool, def, body, _) ->
      eval_bool (Map.Poly.set env ~key:x ~data:(eval_bool env def)) body
  | App _ as t -> (
      let head, args = Term.let_apps t in
      let rec symbol = function
        | TyApp (t, _, _) -> symbol t
        | Con (sym, _) -> sym
        | _ -> failwith "unsupported Boolean test head"
      in
      match (symbol head, args) with
      | BoolTerm.Neq, [ a; b ] -> not (Bool.equal (eval_bool env a) (eval_bool env b))
      | BoolTerm.Eq, [ a; b ] -> Bool.equal (eval_bool env a) (eval_bool env b)
      | _ -> failwith "unsupported Boolean test application")
  | _ -> failwith "unsupported Boolean test term"

let closed_body_capture_checks () =
  let a = Ident.Tvar "capture_a" and y = Ident.Tvar "capture_y" in
  let f = Ident.Tvar "capture_hole" in
  let body = Term.mk_var y in
  let env = Map.Poly.singleton f (Term.mk_lambda [ (a, BoolTerm.SBool) ] body) in
  let application = Term.mk_apps (Term.mk_var f) [ BoolTerm.mk_bool true ] in
  let input =
    BoolTerm.exists [ (y, BoolTerm.SBool) ]
      (Term.mk_apps (BoolTerm.mk_bool_neq ()) [ application; Term.mk_var y ])
  in
  List.iter
    [ ("ordinary", Term.subst_up_to_bound_names);
      ("linear", Term.subst_up_to_bound_names_linear) ]
    ~f:(fun (label, substitute) ->
      let result = substitute env input in
      check (label ^ ": closed body retains its free variable under exists")
        (List.for_all [ false; true ] ~f:(fun value ->
             (* A Boolean unequal to [value] always exists. *)
             eval_bool (Map.Poly.singleton y value) result));
      let result = substitute env application in
      check (label ^ ": noncolliding closed body preserves Boolean values")
        (List.for_all [ false; true ] ~f:(fun value ->
             Bool.equal value (eval_bool (Map.Poly.singleton y value) result)));
      check (label ^ ": noncolliding closed body retains the shortcut")
        (phys_equal result body))

(* Range terms are inserted simultaneously: a free name of one replacement
   remains free even when another entry has that name as its key. *)
let shortcut_simultaneous_checks () =
  let a = Ident.Tvar "sim_a" and b = Ident.Tvar "sim_b" in
  let c = Ident.Tvar "sim_c" and d = Ident.Tvar "sim_d" in
  let f = Ident.Tvar "sim_f" and g = Ident.Tvar "sim_g" in
  let h = Ident.Tvar "sim_h" and z = Ident.Tvar "sim_z" in
  let sink = Ident.Tvar "sim_unused" in
  let var = Term.mk_var in
  let env =
    Map.Poly.of_alist_exn
      [ (f, Term.mk_lambda [ (a, BoolTerm.SBool) ] (var g));
        (g, Term.mk_lambda [ (b, BoolTerm.SBool) ] (var b));
        (h, Term.mk_lambda [ (c, BoolTerm.SBool); (d, BoolTerm.SBool) ] (var z)) ]
  in
  let full = Term.mk_apps (var f) [ BoolTerm.mk_bool true ] in
  let partial = Term.mk_apps (var h) [ BoolTerm.mk_bool true ] in
  let mixed =
    Term.mk_let sink (Sort.mk_arrow BoolTerm.SBool BoolTerm.SBool) partial full
  in
  (* Pure syntax counts free names, independently of substitution and of the
     production free-variable traversal's global function environment. *)
  let rec free = function
    | Var (x, _) -> Set.Poly.singleton x
    | Con _ -> Set.Poly.empty
    | App (a, b, _) -> Set.union (free a) (free b)
    | Bin (_, x, _, body, _) -> Set.remove (free body) x
    | Let (x, _, def, body, _) ->
        Set.union (free def) (Set.remove (free body) x)
    | TyApp (t, _, _) | TyLam (_, t, _) -> free t
  in
  List.iter
    [ ("ordinary", Term.subst_up_to_bound_names);
      ("linear", Term.subst_up_to_bound_names_linear) ]
    ~f:(fun (label, substitute) ->
      check (label ^ ": shortcut does not resubstitute an inserted range")
        (match substitute env full with
        | Var (actual, _) -> Ident.tvar_equal actual g
        | _ -> false);
      check (label ^ ": partial fallback retains inserted free names")
        (Set.equal (free (substitute env mixed)) (Set.Poly.of_list [ g; z ]));
      let closed_env =
        Map.Poly.set env ~key:g
          ~data:(Term.mk_lambda [ (b, BoolTerm.SBool) ] (BoolTerm.mk_bool false))
      in
      check (label ^ ": closed-only partial fallback uses the original input")
        (Set.equal (free (substitute closed_env mixed))
           (Set.Poly.of_list [ g; z ])))

let () =
  closed_body_capture_checks ();
  shortcut_simultaneous_checks ();
  let n = 6 in
  (* (a) *)
  let hs = [ "h1"; "h2"; "h3" ] in
  let env = env_of (List.map hs ~f:(fun h -> (h, closed_hole ~n ~q:7 ~tag:h))) in
  same "(a) closed bodies" env (template ~holes:hs ~n ~disjuncts:2);
  (* (b) *)
  let env_b = Map.Poly.set env ~key:(Ident.Tvar "h4") ~data:(open_hole ~n ~tag:"o") in
  same "(b) an open body beside closed ones" env_b
    (template ~holes:("h4" :: hs) ~n ~disjuncts:3);
  (* (c) *)
  let env_c =
    Map.Poly.set env ~key:(Ident.Tvar "h0")
      ~data:(BoolTerm.and_of [ geq0 "#k0a"; leq0 "#k0b" ])
  in
  same "(c) a nullary hole" env_c
    (BoolTerm.or_of [ v "h0"; template ~holes:hs ~n ~disjuncts:1 ]);
  (* (d) *)
  alpha_eq "(d) an application built in two steps" env
    (BoolTerm.or_of
       [ template ~holes:hs ~n ~disjuncts:1;
         ExtTerm.eq_of int (v "p") (ExtTerm.mk_int Z.zero);
         Term.mk_apps (v "h2") (List.take (args n) 3) |> fun t ->
         Term.mk_apps t (List.drop (args n) 3) ]);
  alpha_eq "(d') a bare partial application" env
    (Term.mk_apps (v "h1") (List.take (args n) 2));
  (* (e) *)
  let env_e =
    Map.Poly.set env ~key:(Ident.Tvar "h5")
      ~data:
        (Term.mk_lambda (params n)
        @@ BoolTerm.forall [ (Ident.Tvar "j", int) ]
             (BoolTerm.imply_of (geq0 "#k5") (ExtTerm.geq_of (v "j") (v "#k6"))))
  in
  alpha_eq "(e) binders in the template and in a closed body" env_e
    (BoolTerm.forall
       [ (Ident.Tvar "a0", int) ]
       (template ~holes:("h5" :: hs) ~n ~disjuncts:2));
  (* (f) *)
  same "(f) an over-application" env
    (Term.mk_apps (Term.mk_apps (v "h1") (args n)) [ v "extra" ]);
  (* (g) an open body with a binder, applied to an argument that mentions
     the binder's name free: the linear substitution must rename it *)
  let env_g =
    env_of
      [ ( "hg",
          Term.mk_lambda (params 2)
          @@ BoolTerm.forall [ (Ident.Tvar "j", int) ]
               (BoolTerm.imply_of (geq0 "#kg")
                  (ExtTerm.geq_of (v "x0") (Term.mk_apps (IntTerm.mk_add ()) [ v "j"; v "x1" ]))) ) ]
  in
  let tg = Term.mk_apps (v "hg") [ v "j"; ExtTerm.mk_int Z.one ] in
  alpha_eq "(g) an open body's binder against a free argument" env_g tg;
  check "(g) the argument's j stays free"
    (Set.mem (Term.fvs_of (Term.subst_up_to_bound_names_linear env_g tg))
       (Ident.Tvar "j"));
  (* (h) open bodies only, several holes and disjuncts, a template binder *)
  let hs_h = [ "o1"; "o2" ] in
  let env_h = env_of (List.map hs_h ~f:(fun h -> (h, open_hole ~n ~tag:h))) in
  alpha_eq "(h) open bodies under a template binder" env_h
    (BoolTerm.forall [ (Ident.Tvar "a0", int) ] (template ~holes:hs_h ~n ~disjuncts:3));
  (* timing: a celled-sized instance -- 14 parameters, 8 holes of 150
     decided qualifiers, 3 disjuncts, 60 atoms *)
  let n = 14 in
  let hs = List.init 8 ~f:(sprintf "g%d") in
  let env = env_of (List.map hs ~f:(fun h -> (h, closed_hole ~n ~q:150 ~tag:h))) in
  let atoms = List.init 60 ~f:(fun _ -> template ~holes:hs ~n ~disjuncts:3) in
  let time f =
    let t0 = Time_float.now () in
    let r = f () in
    (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))
  in
  let olds, t_old = time (fun () -> List.map atoms ~f:(Term.subst env)) in
  let fasts, t_fast =
    time (fun () -> List.map atoms ~f:(Term.subst_up_to_bound_names env))
  in
  check "timed instance: the same terms" (List.equal Stdlib.( = ) olds fasts);
  printf "timed instance (information): subst %.3f s, subst_up_to_bound_names %.3f s\n"
    t_old t_fast;
  (* the same with open bodies: the case [subst_up_to_bound_names] hands to
     [subst] and the linear variant does not *)
  let env_o = env_of (List.map hs ~f:(fun h -> (h, open_hole ~n ~tag:h))) in
  let olds, t_old = time (fun () -> List.map atoms ~f:(Term.subst env_o)) in
  let fasts, t_fast =
    time (fun () -> List.map atoms ~f:(Term.subst_up_to_bound_names env_o))
  in
  let lins, t_lin =
    time (fun () -> List.map atoms ~f:(Term.subst_up_to_bound_names_linear env_o))
  in
  check "timed open instance: the same terms" (List.equal Stdlib.( = ) olds fasts);
  check "timed open instance: linear alpha-equivalent"
    (List.for_all2_exn olds lins ~f:(alpha []));
  printf
    "timed open instance (information): subst %.3f s, subst_up_to_bound_names %.3f s, linear %.3f s\n"
    t_old t_fast t_lin;
  printf "subst_up_to_bound_names: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
