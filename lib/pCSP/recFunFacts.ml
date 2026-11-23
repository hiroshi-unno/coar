(* Facts that follow by induction from COUNTED recursive definitions
   ([RecFunGraph.counted]: [f(x) = ite (x_p <= c) base step], [base] free of
   [f], [step] calling [f] only as [f(x[x_p := x_p - 1])]).  Such an [f] is
   total and its definition has exactly one solution, so every fact below
   holds in every model of the definitions.

   EQUAL DEFINITIONS.  If counted [f] and [g] have the same parameter sorts,
   result sort, counter position and bound, and [g]'s base and step are
   [f]'s once both functions' parameters are renamed to one list and both
   recursive calls to one variable [r], then

     forall x. f(x) = g(x).

   Proof by induction on [max(0, x_p - c)]: at or below the bound both are
   the same [base]; above it both are the same [step] over their values at
   [x_p - 1], which agree by hypothesis.

   APPEND ONE PER STEP.  If [base] is the empty sequence and [step] is
   [f(x[x_p := x_p - 1]) ++ unit(e)] with [e] free of [f], then

     forall x. len(f(x)) = ite (x_p <= c) 0 (x_p - c)
     forall x i. 0 <= i /\ i < x_p - c => nth(f(x), i) = e[x_p := i + c + 1]

   Proof by induction on [x_p - c]: the length grows by one per step; for
   [i] below the shorter value's length [nth(u ++ v, i) = nth(u, i)], so the
   read is the shorter value's, and the read at the last position is [e] at
   [x_p = i + c + 1].  Only reads inside the sequence are stated, so no
   out-of-range read (which the sequence theory leaves unspecified) enters a
   fact; [e] itself is read in the same model as the definition reads it.

   Use.  Conjoined to a satisfiability question whose functions are these
   definitions, the facts change none of its models, so the question with
   them is unsatisfiable exactly when it is without them; a solver that
   cannot find the induction itself may decide the conjunction.  The
   comparison of definitions is syntactic (the printed terms), so it never
   equates two different functions; it misses equal ones written apart. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let sorts_equal s1 s2 =
  List.equal (fun a b -> String.equal (Term.str_of_sort a) (Term.str_of_sort b)) s1 s2

(* the names of the functions applied in [phi] and, transitively, in the
   bodies of the functions of [fenv] they name *)
let reached (fenv : FunEnv.t) phi =
  let names_of apps =
    Set.to_list apps
    |> List.filter_map ~f:(function
         | Term.FunApp (FVar (g, _, _), _, _) -> Some g
         | _ -> None)
  in
  let rec go seen = function
    | [] -> seen
    | g :: rest ->
        if Set.mem seen g then go seen rest
        else
          let next =
            match Map.Poly.find fenv g with
            | Some (_, _, body, _, _) -> names_of (Term.fvar_apps_of body)
            | None -> []
          in
          go (Set.add seen g) (next @ rest)
  in
  go Set.Poly.empty (names_of (Formula.fvar_apps_of phi))

let app_of (d : RecFunGraph.counted) args =
  Term.mk_fvar_app d.name (List.map d.params ~f:snd) d.sret args

(* [d]'s base and step over the variables [xs] (one per parameter, in
   order), the recursive call in the step replaced by the variable [r] *)
let renamed (d : RecFunGraph.counted) xs r =
  let map =
    Map.Poly.of_alist_exn
    @@ List.map2_exn d.params xs ~f:(fun (x, _) (y, s) -> (x, Term.mk_var y s))
  in
  let key = Term.str_of d.rec_call in
  let step =
    Term.map_term true d.step ~f:(fun t ->
        if String.equal (Term.str_of t) key then Term.mk_var r d.sret else t)
  in
  (Term.subst map d.base, Term.subst map step)

let fresh_params (d : RecFunGraph.counted) =
  List.map d.params ~f:(fun (_, s) -> (Ident.mk_fresh_tvar (), s))

let equal_definitions (d1 : RecFunGraph.counted) (d2 : RecFunGraph.counted) =
  if
    Ident.tvar_equal d1.name d2.name
    || d1.pos <> d2.pos
    || (not (Z.equal d1.bound d2.bound))
    || (not (sorts_equal (List.map d1.params ~f:snd) (List.map d2.params ~f:snd)))
    || not (sorts_equal [ d1.sret ] [ d2.sret ])
  then None
  else
    let xs = fresh_params d1 and r = Ident.mk_fresh_tvar () in
    let b1, s1 = renamed d1 xs r and b2, s2 = renamed d2 xs r in
    if
      String.equal (Term.str_of b1) (Term.str_of b2)
      && String.equal (Term.str_of s1) (Term.str_of s2)
    then
      let args = List.map xs ~f:(fun (y, s) -> Term.mk_var y s) in
      Some (Formula.forall xs (Formula.eq (app_of d1 args) (app_of d2 args)))
    else None

let append_one (d : RecFunGraph.counted) =
  let xs = fresh_params d and r = Ident.mk_fresh_tvar () in
  let base, step = renamed d xs r in
  match (base, step) with
  | ( Term.FunApp (T_seq.SqEmpty _, [], _),
      Term.FunApp
        ( T_seq.SqConcat se,
          [ Term.Var (r', _, _); Term.FunApp (T_seq.SqUnit _, [ e ], _) ],
          _ ) )
    when Ident.tvar_equal r r'
         && (not (Set.mem (Term.tvs_of e) r))
         && Set.is_empty
              (Set.filter (Term.fvar_apps_of e) ~f:(function
                | Term.FunApp (FVar (g, _, _), _, _) -> Ident.tvar_equal g d.name
                | _ -> false)) ->
      let args = List.map xs ~f:(fun (y, s) -> Term.mk_var y s) in
      let xp, _ = List.nth_exn xs d.pos in
      let n = Term.mk_var xp T_int.SInt in
      let c = T_int.mk_int d.bound in
      let fx = app_of d args in
      let len_fact =
        Formula.forall xs
          (Formula.eq (T_seq.mk_len se fx)
             (T_bool.mk_if_then_else
                (T_bool.of_formula (Formula.leq n c))
                (T_int.zero ()) (T_int.mk_sub n c)))
      in
      let i = Ident.mk_fresh_tvar () in
      let it = Term.mk_var i T_int.SInt in
      let at_i =
        Term.subst
          (Map.Poly.singleton xp
             (T_int.mk_add it (T_int.mk_add c (T_int.one ()))))
          e
      in
      let nth_fact =
        Formula.forall
          (xs @ [ (i, T_int.SInt) ])
          (Formula.or_of
             [
               Formula.lt it (T_int.zero ());
               Formula.leq (T_int.mk_sub n c) it;
               Formula.eq (T_seq.mk_nth se fx it) at_i;
             ])
      in
      [ len_fact; nth_fact ]
  | _ -> []

(* The facts above for the counted definitions of [fenv] that [phi] reaches
   ([guarded_counter] as in [RecFunGraph.counted_defs]); each is a closed
   formula over the definitions' names.  Draws fresh names: call it inside a
   replay scope where the caller's later names must not move. *)
let of_formula ?guarded_counter (fenv : FunEnv.t) phi =
  let names = reached fenv phi in
  let defs =
    RecFunGraph.counted_defs ?guarded_counter fenv
    |> Map.Poly.filter_keys ~f:(Set.mem names)
    |> Map.Poly.data
  in
  let rec pairs = function
    | [] -> []
    | d :: rest -> List.filter_map rest ~f:(equal_definitions d) @ pairs rest
  in
  pairs defs @ List.concat_map defs ~f:append_one
