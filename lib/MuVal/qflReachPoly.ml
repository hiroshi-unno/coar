open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* A relational invariant of the states a QFL query reaches: one convex
   polyhedron over the numeric (integer and real) arguments per recursive
   function, computed by polyhedral abstract interpretation (Cousot and
   Halbwachs, POPL 1978) with the Apron library's PolKa domain (Jeannet and
   Miné, CAV 2009), and returned only after an SMT solver has proved that the
   family contains every query application point and is closed under the
   equations ([QflReachInv.closed]).  So, as for the interval boxes of
   [QflReachInv], soundness rests on that check alone: the analysis below is a
   heuristic that proposes a candidate, and any over-approximation it makes
   (a dropped non-linear guard, an argument of a non-linear term treated as
   unknown, a widening) can only make the candidate weaker or fail the check,
   never produce an unproved invariant.

   The analysis is the classical one on the QFL system read as a program
   whose control points are the recursive functions:
   - the initial value of a function is the hull of its application points in
     the query (under the query's precondition);
   - an application [Y t] in the body of [X] under the path condition [path]
     (the guards of the enclosing conditionals and, for an enclosing sampling
     [unif r], the range [0 <= r <= 1]) adds to [Y]'s polyhedron the image of
     [X]'s polyhedron met with [path] under [t]: a linear argument by an
     equation, any other one unconstrained (a havoc), every other variable
     projected away;
   - ascending iteration joins (convex hull) the old and the new value, and
     after [widening_delay] rounds widens with thresholds: the linear guards
     of the function's own body, so that a bound a loop test states survives
     the widening;
   - then [narrowing_rounds] descending rounds recompute every function from
     the others, which recovers bounds the widening dropped.
   Linear guards over integer variables are tightened on the way in ([e > 0]
   to [e >= 1], [e <> 0] to the hull of [e <= -1] and [e >= 1]), which is
   exact over the integers. *)

let widening_delay = 3
let max_rounds = 50
let narrowing_rounds = 2
let man = Polka.manager_alloc_strict ()

type abs = Polka.strict Polka.t Apron.Abstract1.t

(* a linear form: coefficients per variable and a constant *)
type lin = { coeffs : (Ident.tvar, Q.t) Map.Poly.t; cst : Q.t }

let lin_const c = { coeffs = Map.Poly.empty; cst = c }

let lin_add a b =
  {
    coeffs =
      Map.Poly.merge a.coeffs b.coeffs ~f:(fun ~key:_ -> function
        | `Both (x, y) ->
            let s = Q.add x y in
            if Q.equal s Q.zero then None else Some s
        | `Left x | `Right x -> Some x);
    cst = Q.add a.cst b.cst;
  }

let lin_scale c a =
  if Q.equal c Q.zero then lin_const Q.zero
  else { coeffs = Map.Poly.map a.coeffs ~f:(Q.mul c); cst = Q.mul c a.cst }

let lin_is_const a = Map.Poly.is_empty a.coeffs
let is_num_sort s = Term.is_real_sort s || Term.is_int_sort s

(* [lin_of t]: [t] as a linear form over its numeric variables, or [None] *)
let rec lin_of t =
  match t with
  | Term.Var (x, s, _) when is_num_sort s ->
      Some { coeffs = Map.Poly.singleton x Q.one; cst = Q.zero }
  | Term.FunApp (T_irb.IntToReal, [ a ], _) -> lin_of a
  | Term.FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ a; b ], _) ->
      Option.map2 (lin_of a) (lin_of b) ~f:lin_add
  | Term.FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ a; b ], _) ->
      Option.map2 (lin_of a) (lin_of b) ~f:(fun a b ->
          lin_add a (lin_scale Q.minus_one b))
  | Term.FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ a ], _) ->
      Option.map (lin_of a) ~f:(lin_scale Q.minus_one)
  | Term.FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ a; b ], _) -> (
      match (lin_of a, lin_of b) with
      | Some a, Some b when lin_is_const a -> Some (lin_scale a.cst b)
      | Some a, Some b when lin_is_const b -> Some (lin_scale b.cst a)
      | _ -> None)
  | Term.FunApp ((T_real.RDiv | T_num.NDiv _), [ a; b ], _) -> (
      match (lin_of a, lin_of b) with
      | Some a, Some b when lin_is_const b && not (Q.equal b.cst Q.zero) ->
          Some (lin_scale (Q.inv b.cst) a)
      | _ -> None)
  | _ -> Option.map (QFL.Unif.constant_of t) ~f:lin_const

(* the Apron side: a variable map from this tree's variables to Apron's *)
let mpqf_of_q q = Mpqf.of_string (Q.to_string q)
let q_of_coeff c = Q.of_string (Mpqf.to_string (Apronext.Coeffext.to_mpqf c))

(* [lincons env vm l typ]: the Apron constraint [l typ 0]; [None] when [l]
   mentions a variable outside [vm] *)
let lincons ?(extra = []) env vm l typ =
  let terms =
    Map.Poly.to_alist l.coeffs
    |> List.map ~f:(fun (x, c) ->
        Option.map (Map.Poly.find vm x) ~f:(fun v ->
            (Apron.Coeff.s_of_mpqf (mpqf_of_q c), v)))
  in
  if List.exists terms ~f:Option.is_none then None
  else
    let e = Apron.Linexpr1.make env in
    Apron.Linexpr1.set_list e
      (List.filter_map terms ~f:Fn.id
      @ List.map extra ~f:(fun (v, c) ->
          (Apron.Coeff.s_of_mpqf (mpqf_of_q c), v)))
      (Some (Apron.Coeff.s_of_mpqf (mpqf_of_q l.cst)));
    Some (Apron.Lincons1.make e typ)

let meet_conss (a : abs) env conss : abs =
  if List.is_empty conss then a
  else
    let arr = Apron.Lincons1.array_make env (List.length conss) in
    List.iteri conss ~f:(fun i c -> Apron.Lincons1.array_set arr i c);
    Apron.Abstract1.meet_lincons_array man a arr

(* the constraints an atom states, as a disjunction of conjunctions of
   [(linear form, Apron type)] meaning [l typ 0]; [None] when the atom is
   not linear (it is then dropped, an over-approximation) *)
let atom_cases ~neg atom =
  match atom with
  | Atom.True _ -> Some (if neg then [] else [ [] ])
  | Atom.False _ -> Some (if neg then [ [] ] else [])
  | Atom.App (Predicate.Psym psym, [ t1; t2 ], _) -> (
      let is_int =
        Term.is_int_sort (Term.sort_of t1) && Term.is_int_sort (Term.sort_of t2)
      in
      match (lin_of t1, lin_of t2) with
      | Some l1, Some l2 -> (
          let e = lin_add l1 (lin_scale Q.minus_one l2) in
          let ne = lin_scale Q.minus_one e in
          let ge l = (l, Apron.Lincons1.SUPEQ) in
          (* [l > 0]; over the integers (integer coefficients) [l - 1 >= 0] *)
          let gt l =
            if is_int then
              (lin_add l (lin_const Q.minus_one), Apron.Lincons1.SUPEQ)
            else (l, Apron.Lincons1.SUP)
          in
          let eq = [ [ (e, Apron.Lincons1.EQ) ] ] in
          let neq = if is_int then Some [ [ gt e ]; [ gt ne ] ] else None in
          let cases =
            match psym with
            | T_real.RGeq | T_int.Geq | T_num.NGeq _ ->
                Some (if neg then [ [ gt ne ] ] else [ [ ge e ] ])
            | T_real.RGt | T_int.Gt | T_num.NGt _ ->
                Some (if neg then [ [ ge ne ] ] else [ [ gt e ] ])
            | T_real.RLeq | T_int.Leq | T_num.NLeq _ ->
                Some (if neg then [ [ gt e ] ] else [ [ ge ne ] ])
            | T_real.RLt | T_int.Lt | T_num.NLt _ ->
                Some (if neg then [ [ ge e ] ] else [ [ gt ne ] ])
            | T_bool.Eq -> if neg then neq else Some eq
            | T_bool.Neq -> if neg then Some eq else neq
            | _ -> None
          in
          match cases with
          | Some _
            when is_int
                 && not
                      (List.for_all (e.cst :: Map.Poly.data e.coeffs)
                         ~f:(fun c -> Z.equal (Q.den c) Z.one)) ->
              (* an integer atom with a non-integer coefficient (a division
                 folded into a constant): the tightening above is not exact,
                 so read it as a real atom instead *)
              None
          | cs -> cs)
      | _ -> None)
  | _ -> None

(* [meet_formula env vm a phi]: [a] met with [phi], over-approximated: a
   non-linear atom or one over a variable outside [vm] is dropped, a
   disjunction is the hull of its disjuncts *)
let rec meet_formula env vm (a : abs) ~neg phi : abs =
  if Apron.Abstract1.is_bottom man a then a
  else
    match phi with
    | Formula.BinaryOp (And, p1, p2, _) when not neg ->
        meet_formula env vm (meet_formula env vm a ~neg p1) ~neg p2
    | Formula.BinaryOp (Or, p1, p2, _) when neg ->
        meet_formula env vm (meet_formula env vm a ~neg p1) ~neg p2
    | Formula.BinaryOp (Or, p1, p2, _) | Formula.BinaryOp (And, p1, p2, _) ->
        Apron.Abstract1.join man
          (meet_formula env vm a ~neg p1)
          (meet_formula env vm a ~neg p2)
    | Formula.BinaryOp (Imply, p1, p2, _) ->
        meet_formula env vm a ~neg (Formula.mk_or (Formula.mk_neg p1) p2)
    | Formula.UnaryOp (Not, p, _) -> meet_formula env vm a ~neg:(not neg) p
    | Formula.Atom (atom, _) -> (
        match atom_cases ~neg atom with
        | None -> a
        | Some [] -> Apron.Abstract1.bottom man env
        | Some cases ->
            let metc conj =
              let conss =
                List.map conj ~f:(fun (l, typ) -> lincons env vm l typ)
              in
              (* a constraint over a variable outside [vm] is dropped *)
              meet_conss a env (List.filter_map conss ~f:Fn.id)
            in
            List.map cases ~f:metc
            |> List.reduce_exn ~f:(Apron.Abstract1.join man))
    | _ -> a

(* the numeric arguments of a function, with their positions *)
let num_args (p : QFL.Pred.t) =
  List.filter_mapi p.args ~f:(fun i (x, s) ->
      if is_num_sort s then Some (i, x, s) else None)

let dim i = Apron.Var.of_string (sprintf "a%d" i)
let tgt i = Apron.Var.of_string (sprintf "t%d" i)

let env_of (p : QFL.Pred.t) =
  Apron.Environment.make [||]
    (Array.of_list (List.map (num_args p) ~f:(fun (i, _, _) -> dim i)))

(* [image ~src preds ((y, args), path) a]: the polyhedron of [y]'s
   arguments reached through the application [y args] under [path] from the
   states in [a] (over [src]'s numeric arguments; [src = None] for the
   query, whose variables are unconstrained) *)
let image ~(src : QFL.Pred.t option) ~(dst : QFL.Pred.t) ((_, args), path)
    (a : abs option) : abs =
  let formals =
    match src with
    | None -> []
    | Some p -> List.map (num_args p) ~f:(fun (i, x, _) -> (x, dim i))
  in
  let others =
    Set.Poly.union_list
      (List.map path ~f:Formula.tvs_of @ List.map args ~f:Term.tvs_of)
    |> Set.to_list
    |> List.filter ~f:(fun x ->
        not (List.Assoc.mem formals ~equal:Ident.tvar_equal x))
    |> List.mapi ~f:(fun k x -> (x, Apron.Var.of_string (sprintf "v%d" k)))
  in
  let vm = Map.Poly.of_alist_exn (formals @ others) in
  let targets = List.map (num_args dst) ~f:(fun (i, _, _) -> (i, tgt i)) in
  let env =
    Apron.Environment.make [||]
      (Array.of_list
         (List.map formals ~f:snd @ List.map others ~f:snd
        @ List.map targets ~f:snd))
  in
  let a =
    match a with
    | Some a -> Apron.Abstract1.change_environment man a env false
    | None -> Apron.Abstract1.top man env
  in
  let a =
    List.fold path ~init:a ~f:(fun a phi ->
        meet_formula env vm a ~neg:false phi)
  in
  let conss =
    List.filter_map targets ~f:(fun (i, t) ->
        match lin_of (List.nth_exn args i) with
        | None -> None (* a non-linear argument: unconstrained *)
        | Some l ->
            (* [t_i - l = 0] *)
            lincons
              ~extra:[ (t, Q.one) ]
              env vm (lin_scale Q.minus_one l) Apron.Lincons1.EQ)
  in
  let a = meet_conss a env conss in
  let tenv =
    Apron.Environment.make [||] (Array.of_list (List.map targets ~f:snd))
  in
  let a = Apron.Abstract1.change_environment man a tenv false in
  Apron.Abstract1.rename_array man a
    (Array.of_list (List.map targets ~f:snd))
    (Array.of_list (List.map targets ~f:(fun (i, _) -> dim i)))

let rec atoms_in = function
  | Formula.Atom (a, _) -> [ a ]
  | Formula.UnaryOp (_, p, _) -> atoms_in p
  | Formula.BinaryOp (_, p1, p2, _) -> atoms_in p1 @ atoms_in p2
  | _ -> []

(* the linear guards of [p]'s body over [p]'s own arguments, both ways, as
   widening thresholds *)
let thresholds (p : QFL.Pred.t) apps =
  let env = env_of p in
  let vm =
    Map.Poly.of_alist_exn
      (List.map (num_args p) ~f:(fun (i, x, _) -> (x, dim i)))
  in
  let atoms =
    List.concat_map apps ~f:(fun (_, path) -> List.concat_map path ~f:atoms_in)
  in
  let conss =
    List.concat_map atoms ~f:(fun atom ->
        List.concat_map [ false; true ] ~f:(fun neg ->
            match atom_cases ~neg atom with
            | Some [ conj ] ->
                List.filter_map conj ~f:(fun (l, typ) ->
                    let typ =
                      match typ with
                      | Apron.Lincons1.SUP -> Apron.Lincons1.SUPEQ
                      | t -> t
                    in
                    match typ with
                    | Apron.Lincons1.SUPEQ -> lincons env vm l typ
                    | _ -> None)
            | _ -> []))
  in
  let arr = Apron.Lincons1.array_make env (List.length conss) in
  List.iteri conss ~f:(fun i c -> Apron.Lincons1.array_set arr i c);
  arr

(* the constraints of [a] as formulas over [p]'s arguments [args] (a list in
   the order of [p.args]); a constraint mixing integer and real arguments is
   left out (a weakening, checked like everything else) *)
let formulas_of (p : QFL.Pred.t) args (a : abs) =
  let nargs = num_args p in
  let arr = Apron.Abstract1.to_lincons_array man a in
  List.init (Apron.Lincons1.array_length arr) ~f:(Apron.Lincons1.array_get arr)
  |> List.filter_map ~f:(fun c ->
      let cs =
        List.filter_map nargs ~f:(fun (i, _, s) ->
            let q = q_of_coeff (Apron.Lincons1.get_coeff c (dim i)) in
            if Q.equal q Q.zero then None
            else
              let x, _ = List.nth_exn args i in
              Some (x, s, q))
      in
      let cst = q_of_coeff (Apron.Lincons1.get_cst c) in
      let all_int = List.for_all cs ~f:(fun (_, s, _) -> Term.is_int_sort s) in
      let all_real =
        List.for_all cs ~f:(fun (_, s, _) -> Term.is_real_sort s)
      in
      let typ = Apron.Lincons1.get_typ c in
      let psym_ok =
        match typ with
        | Apron.Lincons1.SUPEQ | Apron.Lincons1.SUP | Apron.Lincons1.EQ -> true
        | _ -> false
      in
      if (not psym_ok) || List.is_empty cs then None
      else if all_int then
        (* scale to integer coefficients *)
        let den =
          List.fold
            (cst :: List.map cs ~f:(fun (_, _, q) -> q))
            ~init:Z.one
            ~f:(fun acc q -> Z.lcm acc (Q.den q))
        in
        let zi q = Q.to_bigint (Q.mul q (Q.of_bigint den)) in
        let term =
          T_int.mk_sum
            (T_int.mk_int (zi cst))
            (List.map cs ~f:(fun (x, s, q) ->
                 T_int.mk_mul (T_int.mk_int (zi q)) (Term.mk_var x s)))
        in
        let zero = T_int.zero () in
        Some
          (match typ with
          | Apron.Lincons1.SUPEQ -> Formula.geq term zero
          | Apron.Lincons1.SUP -> Formula.gt term zero
          | _ -> Formula.eq term zero)
      else if all_real then
        let term =
          T_real.mk_rsum (T_real.mk_real cst)
            (List.map cs ~f:(fun (x, s, q) ->
                 T_real.mk_rmul (T_real.mk_real q) (Term.mk_var x s)))
        in
        let zero = T_real.rzero () in
        Some
          (match typ with
          | Apron.Lincons1.SUPEQ -> Formula.geq term zero
          | Apron.Lincons1.SUP -> Formula.gt term zero
          | _ -> Formula.eq term zero)
      else None)

let str_of (preds : QFL.Pred.t list) st =
  String.concat_map_list ~sep:"; " preds ~f:(fun (p : QFL.Pred.t) ->
      sprintf "%s: %s"
        (Ident.name_of_tvar p.name)
        (match Map.Poly.find st p.name with
        | None -> "false"
        | Some a ->
            let fs = formulas_of p p.args a in
            if List.is_empty fs then "true"
            else String.concat_map_list ~sep:" /\\ " fs ~f:Formula.str_of))

(* [compute ~is_valid ~preds ~query_params ~query_left query_head]: as
   [QflReachInv.compute], with a polyhedron per function: [Some (guard,
   descr)], [guard name args] the invariant of [name] over [args] (its
   arguments, in order; [false] for a function the query does not reach),
   when [QflReachInv.closed] has proved the family; [None] otherwise, or
   when every function is reached and unconstrained. *)
let compute ~is_valid ~(preds : QFL.Pred.t list) ~query_params:_ ~query_left
    query_head =
  let recursive = Set.Poly.of_list @@ List.map preds ~f:(fun p -> p.name) in
  let find_pred name =
    List.find_exn preds ~f:(fun (p : QFL.Pred.t) ->
        Ident.tvar_equal p.name name)
  in
  let query_path = Option.to_list query_left in
  let query_apps = QflReachInv.apps_of ~recursive query_path query_head in
  let body_apps =
    List.map preds ~f:(fun (p : QFL.Pred.t) ->
        (p, QflReachInv.apps_of ~recursive [] p.body))
  in
  let thr =
    Map.Poly.of_alist_exn
    @@ List.map body_apps ~f:(fun ((p : QFL.Pred.t), apps) ->
        (p.name, thresholds p apps))
  in
  let add st name a =
    if Apron.Abstract1.is_bottom man a then st
    else
      Map.Poly.update st name ~f:(function
        | None -> a
        | Some b -> Apron.Abstract1.join man a b)
  in
  let seed =
    List.fold query_apps ~init:Map.Poly.empty
      ~f:(fun st (((name, _), _) as app) ->
        add st name (image ~src:None ~dst:(find_pred name) app None))
  in
  (* [f st]: the seed joined with every image of [st] *)
  let f st =
    List.fold body_apps ~init:seed ~f:(fun acc ((p : QFL.Pred.t), apps) ->
        match Map.Poly.find st p.name with
        | None -> acc
        | Some a ->
            List.fold apps ~init:acc ~f:(fun acc (((name, _), _) as app) ->
                add acc name
                  (image ~src:(Some p) ~dst:(find_pred name) app (Some a))))
  in
  let equal_st = Map.Poly.equal (fun a b -> Apron.Abstract1.is_eq man a b) in
  let rec ascend k st =
    let nw =
      Map.Poly.merge st (f st) ~f:(fun ~key -> function
        | `Both (o, n) ->
            let j = Apron.Abstract1.join man o n in
            Some
              (if k >= widening_delay then
                 Apron.Abstract1.widening_threshold man o j
                   (Map.Poly.find_exn thr key)
               else j)
        | `Left o -> Some o
        | `Right n -> Some n)
    in
    if equal_st nw st then Some st
    else if k >= max_rounds then None
    else ascend (k + 1) nw
  in
  match ascend 0 seed with
  | None -> None
  | Some post ->
      let descend st =
        List.fold (List.init narrowing_rounds ~f:Fn.id) ~init:st ~f:(fun st _ ->
            f st)
      in
      let inv_of st name =
        Option.map (Map.Poly.find st name) ~f:(fun a ->
            formulas_of (find_pred name) (find_pred name).args a)
      in
      let all_top st =
        Map.length st = List.length preds
        && List.for_all preds ~f:(fun p ->
            Option.value_map (inv_of st p.name) ~default:false ~f:List.is_empty)
      in
      (* the narrowed family first, then the post-fixed point it came from *)
      List.find_map
        [ descend post; post ]
        ~f:(fun st ->
          if all_top st then None
          else if
            QflReachInv.closed ~is_valid ~preds ~query_apps ~body_apps
              (inv_of st)
          then
            let guard name args =
              match Map.Poly.find st name with
              | None -> [ Formula.mk_false () ]
              | Some a -> formulas_of (find_pred name) args a
            in
            Some (guard, str_of preds st)
          else None)
