(* Exact rewrites of the QFL problem the pGCL frontend reduces a bound query
   to, applied before the problem is printed or solved.

   The reduction ([Program.wpt]) gives every loop a function over EVERY
   program variable, so a variable that the program uses only as a control
   flag (assigned constants only: an absorbing "the target was reached" flag,
   a phase counter set to literals) or not at all inside a loop (an initial
   value copied before the loop) stays an argument of each loop function, and
   the post-expectation is a function of its own over the whole state.  A
   hand-written QFL problem for the same program has none of these
   arguments.  The checker asks its templates over every argument and its
   non-negativity conditions at every state of each function's domain,
   reachable or not, so the extra arguments make the same question harder: a
   post-expectation that is the flag itself ([E[reach_hit]]) is not
   non-negative at the states where the flag is negative, which the program
   never reaches.

   Five rewrites remove them.  Each preserves the value the query asks
   about, so each preserves the query's verdict:

   - [specialise]: an argument position that every application fills with a
     numeric constant, or with the caller's own parameter at a position of
     the same kind, ranges over finitely many constants at the states the
     query reaches.  Each function is split into one copy per tuple of those
     constants, and the guards that become closed are decided.  For a
     system of least fixpoints, the copies reachable from the query form a
     system closed under the copies' bodies, whose least solution is the
     original least solution restricted to those constants (each Kleene
     iterate of the copy is the iterate of the original at the constants),
     so the query's value is unchanged.
   - [inline_closed]: a function other than the query's whose value is a
     constant (a closed body, or [F xs = F xs], whose least solution is 0)
     is substituted at its applications.
   - [lift_query_guard]: when the query's function is applied nowhere else
     and its body is [if c then A else B] with [B] a constant that satisfies
     the bound (or the mirror), the query [forall xs. L => H args R b] is
     [forall xs. L /\ c(args) => H' args R b] with [H'] defined by [A]: the
     states where [c] fails satisfy the bound whatever else holds.
   - [drop_unread]: a position whose parameter is read nowhere except as the
     argument of the same kind of position of an application is not read at
     all; the least (and the greatest) solution does not depend on it, so it
     is removed from the definitions, the applications and the query.
   - [merge_affine]: positions of one sort that a function reads only through
     one linear form (a continuation named over every declared variable, as
     [F x r] read only as [r + x]) are merged into one position that carries
     the form's value, and each application passes the form of its
     arguments: the function equals the merged one composed with the form.

   A problem may hold vectors (tuples) in equation bodies and the query's
   bound, standing for its components ([QFL.Problem.components]: the [i]-th
   takes the [i]-th element of every vector), as the pGCL frontend builds for
   a query with a vector of post-expectations.  Each rewrite then acts on
   every component at once and is, on each, an instance of the rewrite
   described: a vector is closed only when every element is, a guard is
   decided by the same evaluation in each component, a candidate set closed
   under the applications of all components is closed under each one's (the
   argument for [specialise] holds for any such closed set, not only the
   greatest), a position is unread only when no component reads it, and a
   query guard is lifted against a vector bound only when every element is
   satisfied.  So every component keeps its value.

   None of them applies unless every equation is a least fixpoint with no
   annotation and no certificate, the shape [Program.wpt] produces for a
   bound or a finiteness query; the problem is returned unchanged otherwise,
   and also when the copies would exceed [max_copies]. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* a bound on the number of copies [specialise] makes: past it the problem is
   returned unchanged, which is the unspecialised question, never a
   different one. *)
let max_copies = 256

let applies (qfl : QFL.Problem.t) =
  List.for_all qfl.preds ~f:(fun (p : QFL.Pred.t) ->
      Stdlib.(p.kind = Predicate.Mu)
      && List.is_empty p.annots && Option.is_none p.cert)
  &&
  match qfl.query with
  | Check q -> not (QFL.Problem.has_eparams q)
  | Finite _ -> true
  | DistCheck _ -> false

let query_head (query : QFL.Problem.query) =
  match query with
  | Check q -> Some (q.name, q.args)
  | Finite f -> Some (f.name, f.args)
  | DistCheck _ -> None

let with_query_args (query : QFL.Problem.query) name args =
  match query with
  | Check q -> QFL.Problem.Check { q with name; args }
  | Finite f -> Finite { f with name; args }
  | DistCheck _ -> query

(* [constant t]: the numeric value of [t] when [t] is closed (no variable, no
   function application) and evaluates to an integer or a real *)
let constant t =
  if not (Set.is_empty (Term.tvs_of t)) then None
  else
    match Evaluator.eval_term t with
    | Value.Int z -> Some (Q.of_bigint z)
    | Value.Real q -> Some q
    | _ -> None
    | exception exn when not (Common.Timer.is_async exn) -> None

let literal sort q =
  if Term.is_int_sort sort && Z.equal (Q.den q) Z.one then
    T_int.mk_int (Q.num q)
  else T_real.mk_real q

(* [decide phi]: [phi] with every closed atom evaluated and the connectives
   over a decided operand folded; [phi] itself (physically) when nothing was
   decided, so that an undecided guard keeps its shape *)
let rec decide phi =
  let open Formula in
  match phi with
  | Atom _ when Set.is_empty (Formula.tvs_of phi) -> (
      match Evaluator.eval phi with
      | b -> mk_bool b
      | exception exn when not (Common.Timer.is_async exn) -> phi)
  | UnaryOp (Not, a, _) ->
      let a' = decide a in
      if is_true a' then mk_false ()
      else if is_false a' then mk_true ()
      else if phys_equal a a' then phi
      else mk_neg a'
  | BinaryOp (((And | Or) as op), a, b, info) ->
      let a' = decide a and b' = decide b in
      let absorbing, neutral =
        match op with And -> (is_false, is_true) | _ -> (is_true, is_false)
      in
      if absorbing a' || absorbing b' then
        match op with And -> mk_false () | _ -> mk_true ()
      else if neutral a' then b'
      else if neutral b' then a'
      else if phys_equal a a' && phys_equal b b' then phi
      else mk_binop ~info op a' b'
  | _ -> phi

(* [rewrite ~app t]: [t] with every guard [decide]d (a decided conditional
   replaced by its branch) and every application [f args] of a function of
   the system (a name in [names]) replaced by [app f args'], [args'] the
   arguments rewritten.  Applications under a binder are rewritten too: the
   rewrites of this module replace an application by one whose arguments are
   among the original's, or by a closed term, so no variable is captured. *)
let rec rewrite ~names ~app t =
  let rw = rewrite ~names ~app in
  match t with
  | Term.Var _ -> t
  | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], info) ->
      let phi = Formula.of_bool_term c in
      let phi' = decide phi in
      if Formula.is_true phi' then rw t1
      else if Formula.is_false phi' then rw t2
      else
        let c = if phys_equal phi phi' then c else T_bool.of_formula phi' in
        Term.mk_fsym_app ~info T_bool.IfThenElse [ c; rw t1; rw t2 ]
  | Term.FunApp (FVar (f, _, _), args, _) when Set.mem names f ->
      app f (List.map args ~f:rw)
  | Term.FunApp (sym, args, info) ->
      Term.mk_fsym_app ~info sym (List.map args ~f:rw)
  | Term.LetTerm (x, s, d, b, info) -> Term.mk_let_term ~info x s (rw d) (rw b)

exception Unsupported

(* [iter_apps ~names f t]: [f bound g args] for every application [g args]
   of a function in [names] in [t], [bound] the variables bound around it;
   raises [Unsupported] when a formula inside [t] applies one *)
let iter_apps ~names f t =
  let rec go bound t =
    match t with
    | Term.Var _ -> ()
    | Term.FunApp (FVar (g, _, _), args, _) when Set.mem names g ->
        f bound g args;
        List.iter args ~f:(go bound)
    | Term.FunApp (T_array.ALambda ((x, _), _), args, _) ->
        List.iter args ~f:(go (Set.add bound x))
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        (* the rewrites do not look inside a formula, so a formula that
           applies a function of the system stops them ([Unsupported]) *)
        if not (Set.is_empty (Set.inter (Formula.tvs_of phi) names)) then
          raise Unsupported;
        List.iter args ~f:(go bound)
    | Term.FunApp (_, args, _) -> List.iter args ~f:(go bound)
    | Term.LetTerm (x, _, d, b, _) ->
        go bound d;
        go (Set.add bound x) b
  in
  go Set.Poly.empty t

let find_pred preds f =
  List.find_exn preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name f)

(* [specialise qfl]: see the header.  The candidate positions are the
   greatest set such that every application of a function in the bodies
   fills each of its candidate positions with a constant or with a parameter
   of the enclosing function at one of ITS candidate positions, and the
   query fills them with constants.  Returns [None] when no position is a
   candidate (nothing to do) or when a step's premise fails. *)
let specialise (qfl : QFL.Problem.t) : QFL.Problem.t option =
  match query_head qfl.query with
  | None -> None
  | Some (head, head_args) ->
      let names = Set.Poly.of_list (List.map qfl.preds ~f:(fun p -> p.name)) in
      let cand = Hashtbl.Poly.create () in
      List.iter qfl.preds ~f:(fun (p : QFL.Pred.t) ->
          Hashtbl.set cand ~key:p.name
            ~data:(Array.create ~len:(List.length p.args) true));
      let is_cand f i =
        match Hashtbl.find cand f with
        | Some a -> i < Array.length a && a.(i)
        | None -> false
      in
      let param_index (p : QFL.Pred.t) x =
        List.findi p.args ~f:(fun _ (y, _) -> Ident.tvar_equal x y)
        |> Option.map ~f:fst
      in
      let drop f i =
        match Hashtbl.find cand f with
        | Some a when i < Array.length a && a.(i) ->
            a.(i) <- false;
            true
        | _ -> false
      in
      (* the query's arguments at candidate positions are constants *)
      List.iteri head_args ~f:(fun i a ->
          if Option.is_none (constant a) then ignore (drop head i : bool));
      let changed = ref true in
      while !changed do
        changed := false;
        List.iter qfl.preds ~f:(fun (p : QFL.Pred.t) ->
            iter_apps ~names
              (fun bound g args ->
                List.iteri args ~f:(fun i a ->
                    if is_cand g i then
                      let ok =
                        Option.is_some (constant a)
                        ||
                        match a with
                        | Term.Var (x, _, _) when not (Set.mem bound x) -> (
                            match param_index p x with
                            | Some j -> is_cand p.name j
                            | None -> false)
                        | _ -> false
                      in
                      if not ok then changed := drop g i || !changed))
              p.body)
      done;
      let cands_of (p : QFL.Pred.t) =
        List.filter_mapi p.args ~f:(fun i _ ->
            if is_cand p.name i then Some i else None)
      in
      if
        not
          (List.exists qfl.preds ~f:(fun p -> not (List.is_empty (cands_of p))))
      then None
      else
        (* the copies, by function and constants, in the order they are met *)
        let copies = Hashtbl.Poly.create () in
        let named = Hash_set.Poly.create () in
        let order = Queue.create () in
        let failed = ref false in
        let copy_of f (vals : Q.t list) =
          let key = (Ident.name_of_tvar f, List.map vals ~f:Q.to_string) in
          match Hashtbl.find copies key with
          | Some (name, _, _) -> name
          | None ->
              (* a function's first copy keeps its name *)
              let name =
                if Hash_set.mem named (fst key) then Ident.mk_fresh_tvar ()
                else (
                  Hash_set.add named (fst key);
                  f)
              in
              if Hashtbl.length copies >= max_copies then failed := true;
              Hashtbl.set copies ~key ~data:(name, f, vals);
              Queue.enqueue order key;
              name
        in
        (* [split p args]: the constants at [p]'s candidate positions and the
     remaining arguments, or [None] when a candidate argument is not a
     constant (a premise of the candidate set that cannot fail once the
     enclosing copy's parameters are substituted) *)
        let split (p : QFL.Pred.t) args =
          let rec go i args vals rest =
            match args with
            | [] -> Some (List.rev vals, List.rev rest)
            | a :: args ->
                if is_cand p.name i then
                  match constant a with
                  | Some v -> go (i + 1) args (v :: vals) rest
                  | None -> None
                else go (i + 1) args vals (a :: rest)
          in
          go 0 args [] []
        in
        let app_of f args =
          let p = find_pred qfl.preds f in
          match split p args with
          | None ->
              failed := true;
              Term.mk_fvar_app f (List.map p.args ~f:snd) T_real.SReal args
          | Some (vals, rest) ->
              let name = copy_of f vals in
              let sorts =
                List.filter_mapi p.args ~f:(fun i (_, s) ->
                    if is_cand p.name i then None else Some s)
              in
              Term.mk_fvar_app name sorts T_real.SReal rest
        in
        let head_app = app_of head head_args in
        let made = ref [] in
        while (not !failed) && not (Queue.is_empty order) do
          let key = Queue.dequeue_exn order in
          let name, f, vals = Hashtbl.find_exn copies key in
          let p = find_pred qfl.preds f in
          let positions = cands_of p in
          let sub =
            Map.Poly.of_alist_exn
              (List.map2_exn positions vals ~f:(fun i v ->
                   let x, s = List.nth_exn p.args i in
                   (x, literal s v)))
          in
          let args =
            List.filteri p.args ~f:(fun i _ -> not (is_cand p.name i))
          in
          let body = rewrite ~names ~app:app_of (Term.subst sub p.body) in
          let arg_constrs =
            List.filter_map p.arg_constrs ~f:(fun phi ->
                let phi = decide (Formula.subst sub phi) in
                if Formula.is_true phi then None
                else (
                  if Formula.is_false phi then failed := true;
                  Some phi))
          in
          made := { p with name; args; body; arg_constrs } :: !made
        done;
        if !failed then None
        else
          let preds = List.rev !made in
          let head', head_args' =
            match head_app with
            | Term.FunApp (FVar (f, _, _), args, _) -> (f, args)
            | _ -> assert false
          in
          Some
            {
              QFL.Problem.preds;
              query = with_query_args qfl.query head' head_args';
            }

(* [inline_closed qfl]: every function other than the query's whose value is
   a constant is substituted at its applications and removed.  A function's
   value is a constant when its body is closed (no variable, no
   application), and it is 0 when its body is its own application to its own
   parameters ([F xs =mu F xs], a loop that never exits: the least solution
   is 0).  Functions with argument constraints are left alone, since their
   value is asked only on their domain. *)
let inline_closed (qfl : QFL.Problem.t) : QFL.Problem.t =
  match query_head qfl.query with
  | None -> qfl
  | Some (head, _) ->
      let value (p : QFL.Pred.t) =
        if Ident.tvar_equal p.name head || not (List.is_empty p.arg_constrs)
        then None
        else if Set.is_empty (Term.tvs_of p.body) then Some p.body
        else
          match p.body with
          | Term.FunApp (FVar (f, _, _), args, _)
            when Ident.tvar_equal f p.name
                 && List.length args = List.length p.args
                 && List.for_all2_exn args p.args ~f:(fun a (x, _) ->
                     match a with
                     | Term.Var (y, _, _) -> Ident.tvar_equal x y
                     | _ -> false) ->
              Some (T_real.rzero ())
          | _ -> None
      in
      let rec go preds =
        match
          List.find_map preds ~f:(fun p ->
              Option.map (value p) ~f:(fun v -> (p, v)))
        with
        | None -> preds
        | Some ((c : QFL.Pred.t), v) ->
            let names = Set.Poly.singleton c.name in
            let app _ _ = v in
            go
              (List.filter_map preds ~f:(fun (p : QFL.Pred.t) ->
                   if Ident.tvar_equal p.name c.name then None
                   else Some { p with body = rewrite ~names ~app p.body }))
      in
      { qfl with preds = go qfl.preds }

(* [lift_query_guard qfl]: see the header *)
let rec lift_query_guard (qfl : QFL.Problem.t) : QFL.Problem.t =
  match qfl.query with
  | Check q when Set.is_empty (Term.tvs_of q.bound) -> (
      let names = Set.Poly.of_list (List.map qfl.preds ~f:(fun p -> p.name)) in
      let applied =
        List.exists qfl.preds ~f:(fun (p : QFL.Pred.t) ->
            let found = ref false in
            iter_apps ~names
              (fun _ g _ -> if Ident.tvar_equal g q.name then found := true)
              p.body;
            !found)
      in
      (* a vector bound (the components of a query with a vector of
         post-expectations, [QFL.Problem.components]) is satisfied by [b]
         when every element is: the lifted guard then holds in every
         component *)
      let rec leaves t =
        if T_tuple.is_tuple_cons t then
          let _, elems, _ = T_tuple.let_tuple_cons t in
          List.concat_map elems ~f:leaves
        else [ t ]
      in
      let satisfies b =
        match
          (constant b, Option.all (List.map (leaves q.bound) ~f:constant))
        with
        | Some v, Some bounds ->
            List.for_all bounds ~f:(fun bound ->
                match (q.kind, q.strict) with
                | LB, false -> Q.geq v bound
                | LB, true -> Q.gt v bound
                | UB, false -> Q.leq v bound
                | UB, true -> Q.lt v bound)
        | _ -> false
      in
      match
        List.find qfl.preds ~f:(fun p -> Ident.tvar_equal p.name q.name)
      with
      | Some h when (not applied) && List.is_empty h.arg_constrs -> (
          let params = Set.Poly.of_list (List.map h.args ~f:fst) in
          match h.body with
          | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _)
            when Set.is_subset (Term.tvs_of c) ~of_:params
                 && (satisfies t1 || satisfies t2) ->
              let phi = Formula.of_bool_term c in
              let guard, body =
                if satisfies t2 then (phi, t1) else (Formula.negate phi, t2)
              in
              let sub =
                Map.Poly.of_alist_exn
                  (List.map2_exn h.args q.args ~f:(fun (x, _) a -> (x, a)))
              in
              let guard = Formula.subst sub guard in
              let left =
                match q.left with
                | None -> guard
                | Some l -> Formula.mk_and l guard
              in
              lift_query_guard
                {
                  preds =
                    List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
                        if Ident.tvar_equal p.name q.name then { p with body }
                        else p);
                  query = Check { q with left = Some left };
                }
          | _ -> qfl)
      | _ -> qfl)
  | _ -> qfl

(* [drop_unread qfl]: see the header.  The unread positions are the greatest
   set such that each one's parameter occurs in its function's body only as
   an argument, at an unread position, of an application, and nowhere in its
   argument constraints. *)
let drop_unread (qfl : QFL.Problem.t) : QFL.Problem.t =
  match query_head qfl.query with
  | None -> qfl
  | Some (head, head_args) ->
      let names = Set.Poly.of_list (List.map qfl.preds ~f:(fun p -> p.name)) in
      let unread = Hashtbl.Poly.create () in
      List.iter qfl.preds ~f:(fun (p : QFL.Pred.t) ->
          Hashtbl.set unread ~key:p.name
            ~data:(Array.create ~len:(List.length p.args) true));
      let is_unread f i =
        match Hashtbl.find unread f with
        | Some a -> i < Array.length a && a.(i)
        | None -> false
      in
      let changed = ref true in
      while !changed do
        changed := false;
        List.iter qfl.preds ~f:(fun (p : QFL.Pred.t) ->
            (* the variables read in [p]'s body: every occurrence, with the
               arguments at unread positions of applications cut out *)
            let cut =
              rewrite ~names
                ~app:(fun g args ->
                  let g' = find_pred qfl.preds g in
                  Term.mk_fvar_app g (List.map g'.args ~f:snd) T_real.SReal
                    (List.mapi args ~f:(fun i a ->
                         if is_unread g i then T_real.rzero () else a)))
                p.body
            in
            let read =
              Set.Poly.union_list
                (Term.tvs_of cut :: List.map p.arg_constrs ~f:Formula.tvs_of)
            in
            let a = Hashtbl.find_exn unread p.name in
            List.iteri p.args ~f:(fun i (x, _) ->
                if a.(i) && Set.mem read x then (
                  a.(i) <- false;
                  changed := true)))
      done;
      if
        not
          (List.exists qfl.preds ~f:(fun (p : QFL.Pred.t) ->
               List.existsi p.args ~f:(fun i _ -> is_unread p.name i)))
      then qfl
      else
        let keep f l = List.filteri l ~f:(fun i _ -> not (is_unread f i)) in
        let app g args =
          let g' = find_pred qfl.preds g in
          Term.mk_fvar_app g
            (List.map (keep g g'.args) ~f:snd)
            T_real.SReal (keep g args)
        in
        let preds =
          List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
              {
                p with
                args = keep p.name p.args;
                body = rewrite ~names ~app p.body;
              })
        in
        let args = keep head head_args in
        let query =
          match with_query_args qfl.query head args with
          | Check q ->
              let used =
                Set.Poly.union_list
                  (Term.tvs_of q.bound
                  :: Option.value_map q.left ~default:Set.Poly.empty
                       ~f:Formula.tvs_of
                  :: List.map args ~f:Term.tvs_of)
              in
              QFL.Problem.Check
                {
                  q with
                  params =
                    List.filter q.params ~f:(fun (x, _) -> Set.mem used x);
                }
          | Finite f ->
              let used =
                Set.Poly.union_list
                  (Option.value_map f.left ~default:Set.Poly.empty
                     ~f:Formula.tvs_of
                  :: List.map args ~f:Term.tvs_of)
              in
              Finite
                {
                  f with
                  params =
                    List.filter f.params ~f:(fun (x, _) -> Set.mem used x);
                }
          | DistCheck _ as q -> q
        in
        { preds; query }

(* The affine view of an arithmetic term, for [merge_affine]: a sum of items
   in their order of occurrence, each a constant, a coefficient times one of
   the merged parameters, or a coefficient times any other term (kept as it
   is). *)
type item = IConst of Q.t | IParam of Ident.tvar * Q.t | IOther of Q.t * Term.t

(* [arith_node ~is_s t]: [t] is a node [flatten] looks through: a parameter
   being merged, a sum, a difference, a negation, or a product with a closed
   factor *)
let arith_node ~is_s t =
  match t with
  | Term.Var (x, _, _) -> is_s x
  | Term.FunApp
      ( ( T_int.Add | T_int.Sub | T_int.Neg | T_int.Nop | T_real.RAdd
        | T_real.RSub | T_real.RNeg ),
        _,
        _ ) ->
      true
  | Term.FunApp ((T_int.Mul | T_real.RMul), [ a; b ], _) ->
      Option.is_some (constant a) || Option.is_some (constant b)
  | _ -> false

(* [flatten ~is_s t]: the items of [t] read as [sum], in order; their sum
   equals [t] in integer and in real arithmetic alike (only additions,
   subtractions, negations and products by a closed factor are looked
   through) *)
let flatten ~is_s t =
  let rec go coeff t acc =
    match t with
    | Term.Var (x, _, _) when is_s x -> IParam (x, coeff) :: acc
    | Term.FunApp (T_int.Int n, [], _) -> IConst (Q.mul coeff (Q.of_bigint n)) :: acc
    | Term.FunApp (T_real.Real q, [], _) -> IConst (Q.mul coeff q) :: acc
    | Term.FunApp ((T_int.Neg | T_real.RNeg), [ a ], _) -> go (Q.neg coeff) a acc
    | Term.FunApp (T_int.Nop, [ a ], _) -> go coeff a acc
    | Term.FunApp ((T_int.Add | T_real.RAdd), [ a; b ], _) ->
        go coeff b (go coeff a acc)
    | Term.FunApp ((T_int.Sub | T_real.RSub), [ a; b ], _) ->
        go (Q.neg coeff) b (go coeff a acc)
    | Term.FunApp ((T_int.Mul | T_real.RMul), [ a; b ], _) -> (
        match (constant a, constant b) with
        | Some c, _ -> go (Q.mul coeff c) b acc
        | None, Some c -> go (Q.mul coeff c) a acc
        | None, None -> IOther (coeff, t) :: acc)
    | _ -> IOther (coeff, t) :: acc
  in
  List.rev (go Q.one t [])

let scale sort q t =
  if Q.equal q Q.one then t
  else if Q.equal q Q.minus_one then
    if Term.is_int_sort sort then T_int.mk_neg t else T_real.mk_rneg t
  else if Term.is_int_sort sort then T_int.mk_mul (literal sort q) t
  else T_real.mk_rmul (literal sort q) t

let sum sort = function
  | [] -> literal sort Q.zero
  | t :: ts ->
      List.fold ts ~init:t ~f:(fun acc t ->
          if Term.is_int_sort sort then T_int.mk_add acc t
          else T_real.mk_radd acc t)

let comparison = function
  | T_int.Leq | T_int.Geq | T_int.Lt | T_int.Gt | T_real.RLeq | T_real.RGeq
  | T_real.RLt | T_real.RGt | T_bool.Eq | T_bool.Neq ->
      true
  | _ -> false

let numeric sort = Term.is_int_sort sort || Term.is_real_sort sort

exception No_merge

(* [abstract ~sort ~form ~pivot t]: [t] with every read of the parameters in
   [form] (a map from parameter to coefficient [a_x], all non-zero, of sort
   [sort]) replaced through [y], the parameter [pivot] standing for [l =
   sum a_x x]; raises [No_merge] unless every such read lies in an
   arithmetic node whose merged part is [c * l] for a constant [c] (an
   integer for an integer sort), or in an atom comparing two sides whose
   difference is such a node.  Guarantees: the result mentions no parameter
   of [form] other than [pivot], and substituting [l] for [pivot] in it gives
   a term equal to [t] in value (each rebuilt node is [c * l + rest] with
   [rest] the node's other items, in their order).  Assumes no binder inside
   [t] binds a parameter of [form] ([No_merge] otherwise). *)
let abstract ~sort ~form ~pivot =
  let params = Set.Poly.of_list (Map.Poly.keys form) in
  let is_s x = Map.Poly.mem form x in
  let a_pivot = Map.Poly.find_exn form pivot in
  let disjoint vs = Set.is_empty (Set.inter vs params) in
  let rec term t =
    if disjoint (Term.tvs_of t) then t
    else if arith_node ~is_s t then node (flatten ~is_s t)
    else
      match t with
      | Term.Var _ -> raise No_merge
      | Term.FunApp (T_array.ALambda ((x, _), _), _, _) when Set.mem params x ->
          raise No_merge
      | Term.FunApp (T_bool.Formula phi, args, info) ->
          Term.mk_fsym_app ~info
            (T_bool.Formula (formula phi))
            (List.map args ~f:term)
      | Term.FunApp (sym, args, info) ->
          Term.mk_fsym_app ~info sym (List.map args ~f:term)
      | Term.LetTerm (x, _, _, _, _) when Set.mem params x -> raise No_merge
      | Term.LetTerm (x, s, d, b, info) ->
          Term.mk_let_term ~info x s (term d) (term b)
  and node items =
    let coeff x =
      List.fold items ~init:Q.zero ~f:(fun acc -> function
        | IParam (y, c) when Ident.tvar_equal x y -> Q.add acc c
        | _ -> acc)
    in
    let c = Q.div (coeff pivot) a_pivot in
    if
      not
        (Map.Poly.for_alli form ~f:(fun ~key:x ~data:a ->
             Q.equal (coeff x) (Q.mul c a)))
    then raise No_merge;
    if Term.is_int_sort sort && not (Z.equal (Q.den c) Z.one) then
      raise No_merge;
    let const =
      List.fold items ~init:Q.zero ~f:(fun acc -> function
        | IConst q -> Q.add acc q
        | _ -> acc)
    in
    let y = Term.mk_var pivot sort in
    let placed_y = ref false and placed_const = ref false in
    let parts =
      List.filter_map items ~f:(function
        | IParam _ ->
            if !placed_y || Q.equal c Q.zero then None
            else (
              placed_y := true;
              Some (scale sort c y))
        | IConst _ ->
            if !placed_const || Q.equal const Q.zero then None
            else (
              placed_const := true;
              Some (literal sort const))
        | IOther (q, t) -> Some (scale sort q (term t)))
    in
    sum sort parts
  and formula phi =
    match phi with
    | Formula.Atom (Atom.App (Predicate.Psym psym, [ t1; t2 ], ainfo), info)
      when comparison psym && numeric (Term.sort_of t1) -> (
        try
          Formula.mk_atom ~info
            (Atom.mk_psym_app ~info:ainfo psym [ term t1; term t2 ])
        with No_merge ->
          let s1 = Term.sort_of t1 in
          let diff =
            if Term.is_int_sort s1 then T_int.mk_sub t1 t2
            else T_real.mk_rsub t1 t2
          in
          Formula.mk_atom ~info
            (Atom.mk_psym_app ~info:ainfo psym [ term diff; literal s1 Q.zero ]))
    | Formula.Atom (Atom.App ((Predicate.Psym _ as p), ts, ainfo), info)
    | Formula.Atom (Atom.App ((Predicate.Var _ as p), ts, ainfo), info) ->
        Formula.mk_atom ~info (Atom.mk_app ~info:ainfo p (List.map ts ~f:term))
    | Formula.Atom (Atom.App (Predicate.Fixpoint _, _, _), _) -> raise No_merge
    | Formula.Atom ((Atom.True _ | Atom.False _), _) -> phi
    | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (formula p)
    | Formula.BinaryOp (op, p, q, info) ->
        Formula.mk_binop ~info op (formula p) (formula q)
    | Formula.Bind (b, senv, p, info) ->
        if List.exists senv ~f:(fun (x, _) -> Set.mem params x) then
          raise No_merge;
        Formula.mk_bind ~info b senv (formula p)
    | Formula.LetFormula (x, s, d, p, info) ->
        if Set.mem params x then raise No_merge;
        Formula.mk_let_formula ~info x s (term d) (formula p)
    | Formula.LetRec _ -> raise No_merge
  in
  term

(* [forms ~params t]: the candidate merged parts of [t]: for each arithmetic
   node of [t] (and each difference of a comparison's sides), its
   coefficients on the parameters [params] (all of one sort) when at least
   two are non-zero, in the order met *)
let forms ~params t =
  let is_s x = List.mem params x ~equal:Ident.tvar_equal in
  let found = ref [] in
  let record items =
    let v =
      List.fold items ~init:Map.Poly.empty ~f:(fun acc -> function
        | IParam (x, c) -> Map.Poly.update acc x ~f:(function
            | None -> c
            | Some d -> Q.add c d)
        | _ -> acc)
      |> Map.Poly.filter ~f:(fun c -> not (Q.equal c Q.zero))
    in
    if Map.Poly.length v >= 2 then found := v :: !found
  in
  let rec term t =
    if arith_node ~is_s t then (
      let items = flatten ~is_s t in
      record items;
      List.iter items ~f:(function IOther (_, t) -> sub t | _ -> ()))
    else sub t
  and sub t =
    match t with
    | Term.Var _ -> ()
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        formula phi;
        List.iter args ~f:term
    | Term.FunApp (_, args, _) -> List.iter args ~f:term
    | Term.LetTerm (_, _, d, b, _) ->
        term d;
        term b
  and formula phi =
    match phi with
    | Formula.Atom (Atom.App (Predicate.Psym psym, [ t1; t2 ], _), _)
      when comparison psym && numeric (Term.sort_of t1) ->
        term t1;
        term t2;
        let s1 = Term.sort_of t1 in
        record
          (flatten ~is_s
             (if Term.is_int_sort s1 then T_int.mk_sub t1 t2
              else T_real.mk_rsub t1 t2))
    | Formula.Atom (Atom.App (_, ts, _), _) -> List.iter ts ~f:term
    | Formula.Atom _ -> ()
    | Formula.UnaryOp (_, p, _) -> formula p
    | Formula.BinaryOp (_, p, q, _) ->
        formula p;
        formula q
    | Formula.Bind (_, _, p, _) -> formula p
    | Formula.LetFormula (_, _, d, p, _) ->
        term d;
        formula p
    | Formula.LetRec _ -> ()
  in
  term t;
  List.rev !found

(* [map_apps ~f t]: [t] with every application [f args] of the function [f]
   replaced by [app sym args'], [args'] the arguments rewritten, and nothing
   else touched (no guard is decided); [Unsupported] when a formula inside
   [t] mentions [f], which this traversal does not enter *)
let map_apps ~f:fn ~app =
  let rec go t =
    match t with
    | Term.Var _ -> t
    | Term.FunApp ((FVar (g, _, _) as sym), args, _) when Ident.tvar_equal g fn
      ->
        app sym (List.map args ~f:go)
    | Term.FunApp (T_bool.Formula phi, _, _)
      when Set.mem (Formula.tvs_of phi) fn ->
        raise Unsupported
    | Term.FunApp (sym, args, info) ->
        Term.mk_fsym_app ~info sym (List.map args ~f:go)
    | Term.LetTerm (x, s, d, b, info) -> Term.mk_let_term ~info x s (go d) (go b)
  in
  go

(* [merge_affine qfl]: positions of one function merged into one where the
   function reads them only through one linear form.  For a function [F]
   with parameters [p], a set [S] of at least two of them of one numeric
   sort, and a linear form [l = sum_{x in S} a_x x] (every [a_x] non-zero;
   integers with no common divisor for an integer sort), when every read of
   [S] in [F]'s body -- after [F]'s own applications are rewritten as below
   -- lies inside an arithmetic node whose [S]-part is [c * l], [F]'s
   positions [S] are replaced by one, [y] (the first of them, keeping its
   name): each node becomes [c * y] plus its other items, and every
   application [F e], in every body and in the query, passes [l(e_S)] at
   [y].
   Exactness: with [G] the rewritten function, every Kleene iterate satisfies
   [F_n p = G_n (l p_S) p_rest] (induction on [n]: the body rewritten
   reads [S] only through [l], and the applications are rewritten the same
   way), so the least solutions satisfy [F = G o l], and every other function
   and the query keep their values; recursive functions included.
   Assumes the shape [applies] checks (least fixpoints only).  Leaves a
   function whose argument constraints mention a position of [S] alone (the
   constraints would have to be read through [l] too).  Each merge removes
   a position, so the loop ends; [qfl] is returned itself when nothing
   merges. *)
let merge_affine (qfl : QFL.Problem.t) : QFL.Problem.t =
  match query_head qfl.query with
  | None -> qfl
  | Some _ ->
      let try_merge (qfl : QFL.Problem.t) (p : QFL.Pred.t) =
        let by_sort =
          List.filter_map p.args ~f:(fun (_, s) ->
              if numeric s then Some s else None)
          |> List.dedup_and_sort ~compare:Stdlib.compare
        in
        let index x =
          List.findi p.args ~f:(fun _ (y, _) -> Ident.tvar_equal x y)
          |> Option.value_exn |> fst
        in
        let attempt sort (v : (Ident.tvar, Q.t) Map.Poly.t) =
          let pivot =
            List.min_elt (Map.Poly.keys v) ~compare:(fun x y ->
                Int.compare (index x) (index y))
            |> Option.value_exn
          in
          let form =
            if Term.is_int_sort sort then
              let g =
                Map.Poly.fold v ~init:Z.zero ~f:(fun ~key:_ ~data:c g ->
                    Z.gcd g (Q.num c))
              in
              let g = if Q.sign (Map.Poly.find_exn v pivot) < 0 then Z.neg g else g in
              Map.Poly.map v ~f:(fun c -> Q.div c (Q.of_bigint g))
            else
              let a = Map.Poly.find_exn v pivot in
              Map.Poly.map v ~f:(fun c -> Q.div c a)
          in
          let merged x = Map.Poly.mem form x in
          if
            List.exists p.arg_constrs ~f:(fun phi ->
                Set.exists (Formula.tvs_of phi) ~f:merged)
          then None
          else
            let positions =
              List.filter_mapi p.args ~f:(fun i (x, _) ->
                  if merged x then Some i else None)
            in
            let keep i = not (List.mem positions i ~equal:Int.equal) || i = index pivot in
            (* [F e] -> [F (l e_S) e_rest] *)
            let app sym args =
              let l_of =
                List.filter_mapi args ~f:(fun i e ->
                    let x, _ = List.nth_exn p.args i in
                    Option.map (Map.Poly.find form x) ~f:(fun a -> (a, e)))
              in
              let l =
                match Option.all (List.map l_of ~f:(fun (_, e) -> constant e)) with
                | Some vs ->
                    literal sort
                      (List.fold2_exn l_of vs ~init:Q.zero ~f:(fun acc (a, _) v ->
                           Q.add acc (Q.mul a v)))
                | None -> sum sort (List.map l_of ~f:(fun (a, e) -> scale sort a e))
              in
              let args =
                List.filter_mapi args ~f:(fun i e ->
                    if i = index pivot then Some l
                    else if keep i then Some e
                    else None)
              in
              match sym with
              | FVar (g, sorts, sret) ->
                  Term.mk_fvar_app g
                    (List.filteri sorts ~f:(fun i _ -> keep i))
                    sret args
              | _ -> assert false
            in
            let rw = map_apps ~f:p.name ~app in
            match
              abstract ~sort ~form ~pivot (rw p.body)
            with
            | exception No_merge -> None
            | body ->
                let preds =
                  List.map qfl.preds ~f:(fun (q : QFL.Pred.t) ->
                      if Ident.tvar_equal q.name p.name then
                        { q with args = List.filteri q.args ~f:(fun i _ -> keep i); body }
                      else { q with body = rw q.body })
                in
                let query =
                  match query_head qfl.query with
                  | Some (head, args) when Ident.tvar_equal head p.name -> (
                      match
                        rw
                          (Term.mk_fvar_app head
                             (List.map p.args ~f:snd)
                             T_real.SReal args)
                      with
                      | Term.FunApp (FVar (_, _, _), args, _) ->
                          with_query_args qfl.query head args
                      | _ -> assert false)
                  | _ -> qfl.query
                in
                Some QFL.Problem.{ preds; query }
        in
        List.find_map by_sort ~f:(fun sort ->
            let params =
              List.filter_map p.args ~f:(fun (x, s) ->
                  if Stdlib.(s = sort) then Some x else None)
            in
            if List.length params < 2 then None
            else
              forms ~params p.body
              |> List.dedup_and_sort ~compare:(fun v w ->
                     Stdlib.compare (Map.Poly.to_alist v) (Map.Poly.to_alist w))
              |> List.find_map ~f:(attempt sort))
      in
      let rec loop qfl =
        match
          List.find_map qfl.QFL.Problem.preds ~f:(try_merge qfl)
        with
        | None -> qfl
        | Some qfl ->
            Common.ActCensus.note "pgcl_reduce.merge_affine";
            loop qfl
      in
      loop qfl

(* [reduce qfl]: the five rewrites, in the order that lets each feed the
   next: specialisation decides the flag's guards and leaves copies whose
   values are constants, whose substitution exposes the query's guard, and
   all three leave arguments the fourth rewrite drops; the positions left
   are then merged where a function reads them through one linear form.
   Returns [qfl] itself when the problem is not of the shape every rewrite
   assumes ([applies]) *)
let reduce (qfl : QFL.Problem.t) : QFL.Problem.t =
  (* reported so that a census of [pgcl_reduce.merge_affine] can tell a run
     that never reached the rewrites from one where nothing merged *)
  Common.ActCensus.note "pgcl_reduce.reached";
  if not (applies qfl) then qfl
  else
    match
      let qfl = Option.value (specialise qfl) ~default:qfl in
      merge_affine (drop_unread (lift_query_guard (inline_closed qfl)))
    with
    | reduced -> reduced
    | exception Unsupported -> qfl
