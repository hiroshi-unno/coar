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

   Four rewrites remove them.  Each preserves the value the query asks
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
      let satisfies b =
        match (constant b, constant q.bound) with
        | Some v, Some bound -> (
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

(* [reduce qfl]: the four rewrites, in the order that lets each feed the
   next: specialisation decides the flag's guards and leaves copies whose
   values are constants, whose substitution exposes the query's guard, and
   all three leave arguments the last rewrite drops.  Returns [qfl] itself
   when the problem is not of the shape every rewrite assumes ([applies]) *)
let reduce (qfl : QFL.Problem.t) : QFL.Problem.t =
  if not (applies qfl) then qfl
  else
    match
      let qfl = Option.value (specialise qfl) ~default:qfl in
      drop_unread (lift_query_guard (inline_closed qfl))
    with
    | reduced -> reduced
    | exception Unsupported -> qfl
