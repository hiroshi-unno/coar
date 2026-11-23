(* The order-1 back end: a linear-time property of a first-order program of
   the framework's source calculus, given in LTL, as a muCLP problem.

   The construction is that of Kobayashi, Nishikawa, Igarashi and Unno,
   "Temporal Verification of Programs via First-Order Fixpoint Logic" (SAS
   2019), Section 3.2.  For a non-deterministic Buechi automaton A of the
   negated property and each top-level function f there are two predicate
   families:
   - [Fin f q b q' (x, r)]: some terminating run of [f x] moves A from [q] to
     [q'], visits an accepting state on the way iff [b] (the start state not
     counted) and returns [r]; least fixpoints;
   - [Inf f q b (x)]: some infinite run of [f x] is accepted by A from [q];
     a greatest fixpoint when [b] (an accepting state was visited since the
     enclosing call), a least one otherwise.
   The [b] = true infinite predicates come first (the outer, greatest
   block), then the others (the inner, least block); the query asks whether
   some run of [main] is accepted, and the problem returned is its dual, so
   [valid] means that every run satisfies the property.

   The program's word.  An operation no handler catches ([op(V)]) and
   [event a] emit one event each, the operation's result being any value of
   its sort; nothing else emits.  A run whose events are finitely many (it
   returns, an assertion fails, [fail] runs, or it goes on forever without
   another event) has its event sequence padded with the letter of no event
   repeated forever.  A failed assertion or [fail] emits the event [fail]
   and ends the run, so that [G !fail] states assertion safety.  Two
   additions make the paper's construction read that word exactly:
   - a letter tau is taken at the entry of every function (every infinite
     run of a first-order program enters functions infinitely often), and
     the automaton is extended with a tail copy of its states: at a tau it
     either stays where it is without counting an accepting visit, or moves
     to the tail copy reading the no-event letter, after which no event may
     occur and every further tau is read as the no-event letter;
   - a run that ends (the entry returns, or after the event [fail]) is
     accepted when the automaton accepts the no-event letter repeated forever
     from its state ([acc_tau], decided on the automaton).
   An event the formula does not mention reads as the valuation with every
   atom false, as the no-event letter does.

   The fragment: top-level pure functions over [int], [bool] and [unit]
   (possibly recursive), applied to all their arguments wherever they occur;
   values, integer and Boolean primitives, [let], [if], [assert], [fail],
   operations and events, an abstraction applied in place; no handler, no
   tuple, no function value passed, stored or returned.  A polymorphic
   function is copied per instance of its sort variables at each call.  The entry is
   the item [main]: a function is run from every value of its parameters, an
   impure item's body is the run.  Anything else is refused by name.

   Contract: [problem prog ~ltl] is a muCLP problem whose validity is
   equivalent to "every run of [main] has a padded event word satisfying
   [ltl]", provided the paper's Theorem 1 and the padding construction
   above are correct (the latter is argued, not proved).  Only the
   predicates reachable from the query are generated. *)

open Core
open Ast
open Ast.LogicOld
open CpsLang

let refuse fmt = Common.Refusal.refuse fmt

(** {2 The automaton} *)

(* An NBA over the events, with the tail copy: base states [0 .. n-1], tail
   states [n .. 2n-1] ([n + q] is [q]'s copy). *)
type aut = {
  n : int;
  init : int;
  final : bool array;  (** of the base states *)
  succ : string option -> int -> int list;
      (** the base successors of a base state on a letter: [Some e] the event
          [e], [None] the valuation with every atom false *)
  acc_tau : bool array;  (** of the base states *)
}

let base a s = if s < a.n then s else s - a.n
let is_final a s = a.final.(base a s)
let states a = List.init (2 * a.n) ~f:Fn.id

(* the successors of [s] on the event [e] *)
let step_event a s e = if s < a.n then a.succ (Some e) s else []

(* the start states of a function entered at [s], each with whether an
   accepting state is visited on the way: the tau read as a no-op, or as the
   no-event letter into the tail copy *)
let alt a s =
  let switch = List.map (a.succ None (base a s)) ~f:(fun q -> a.n + q) in
  (if s < a.n then [ (s, false) ] else [])
  @ List.map switch ~f:(fun s' -> (s', is_final a s'))

(* [acc_tau]: the no-event letter repeated forever is accepted from a base
   state: an accepting state on a cycle of no-event steps is reachable *)
let compute_acc_tau n final succ_none =
  let reach q =
    let seen = Array.create ~len:n false in
    let rec go = function
      | [] -> ()
      | q :: rest ->
          let next = List.filter (succ_none q) ~f:(fun q' -> not seen.(q')) in
          List.iter next ~f:(fun q' -> seen.(q') <- true);
          go (next @ rest)
    in
    go [ q ];
    seen
  in
  let reach_all = Array.init n ~f:reach in
  (* [reach_all.(q).(q')]: q' is reached from q in one or more steps *)
  Array.init n ~f:(fun q ->
      List.exists (List.init n ~f:Fn.id) ~f:(fun f ->
          final.(f) && (q = f || reach_all.(q).(f)) && reach_all.(f).(f)))

(* the guard of a never-claim transition under a letter: the atom of the
   event true and every other false *)
let rec holds letter (phi : Formula.t) =
  match phi with
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar p, _), [], _), _) -> (
      match letter with Some p' -> String.equal p p' | None -> false)
  | Formula.UnaryOp (Formula.Not, f, _) -> not (holds letter f)
  | Formula.BinaryOp (Formula.And, f1, f2, _) ->
      holds letter f1 && holds letter f2
  | Formula.BinaryOp (Formula.Or, f1, f2, _) ->
      holds letter f1 || holds letter f2
  | _ -> refuse "[buchi] a guard of the automaton: %s" (Formula.str_of phi)

(* the event a failed assertion or [fail] emits before the run ends *)
let fail_event = "fail"

let ltl3ba_keywords = [ "true"; "false"; "U"; "V"; "R"; "X"; "F"; "G" ]

(* The formula with every atom (an identifier that is not an LTL3BA keyword)
   renamed [p<k>], and the atoms in order of first occurrence. *)
let rename_atoms ltl =
  let buf = Buffer.create (String.length ltl) in
  let atoms = ref [] in
  let is_start c = Char.is_alpha c || Char.equal c '_' in
  let is_body c = Char.is_alphanum c || Char.equal c '_' || Char.equal c '\'' in
  let len = String.length ltl in
  let rec go i =
    if i < len then
      if is_start ltl.[i] then (
        let j = ref i in
        while !j < len && is_body ltl.[!j] do
          incr j
        done;
        let id = String.sub ltl ~pos:i ~len:(!j - i) in
        (if List.mem ltl3ba_keywords id ~equal:String.equal then
           Buffer.add_string buf id
         else
           let k =
             match
               List.findi !atoms ~f:(fun _ a -> String.equal a id)
             with
             | Some (k, _) -> k
             | None ->
                 atoms := !atoms @ [ id ];
                 List.length !atoms - 1
           in
           Buffer.add_string buf (sprintf "p%d" k));
        go !j)
      else if
        Char.equal ltl.[i] '"' || Char.equal ltl.[i] '$'
        || Char.equal ltl.[i] '`' || Char.equal ltl.[i] '\\'
      then refuse "[buchi] the LTL formula holds the character %c" ltl.[i]
      else (
        Buffer.add_char buf ltl.[i];
        go (i + 1))
  in
  go 0;
  (Buffer.contents buf, !atoms)

(* The automaton of the negation of [ltl] (LTL3BA's never claim), its atoms
   being event names. *)
let aut_of_ltl ~print ltl =
  let renamed, atoms = rename_atoms ltl in
  let claim =
    try
      Common.Util.Command.sync_command
        (Common.Util.Command.resolve_tool "ltl3ba")
        [ "-f"; "\"!(" ^ renamed ^ ")\"" ]
        []
      |> String.concat ~sep:"\n"
    with Common.Util.Command.Shell_error out ->
      refuse "[buchi] ltl3ba failed on !(%s): %s" renamed out
  in
  print @@ lazy (sprintf "[buchi] never claim of !(%s):\n%s" renamed claim);
  let ba =
    match C.BaParser.from_string claim with
    | Ok ba -> ba
    | Error err -> refuse "[buchi] the never claim does not parse: %s" err
  in
  let n, init, finals, trans = C.CSyntax.BuchiAutomaton.let_ba ba in
  let final = Array.init n ~f:(Set.mem finals) in
  let pname e =
    match List.findi atoms ~f:(fun _ a -> String.equal a e) with
    | Some (k, _) -> Some (sprintf "p%d" k)
    | None -> None
  in
  let succ letter q =
    let letter = Option.bind letter ~f:pname in
    List.filter_map trans.(q) ~f:(fun (q', c) ->
        if holds letter c then Some q' else None)
    |> List.dedup_and_sort ~compare:Int.compare
  in
  let acc_tau = compute_acc_tau n final (succ None) in
  ({ n; init; final; succ; acc_tau }, atoms)

(** {2 The program} *)

type fn = {
  fname : string;
  params : (tvar * Sort.t) list;  (** with [unit] parameters *)
  result : Sort.t;
  body : comp;
  inst : sort_subst;
      (** the instance of a polymorphic function's sort variables this copy
          is for (empty for the function as written) *)
}

(* symbolic values: a term of sort int or bool, unit, a partial application
   of a top-level function or of a primitive *)
type sv =
  | T of Term.t
  | U
  | Partial of fn * sv list
  | PrimP of string * Term.t list
  | Clo of binder * comp * (tvar * sv) list
      (** an abstraction with the values of its free variables, which may only
          be applied ([(fun x -> M) V] reads as [M] with [x] bound) *)

type st = {
  aut : aut;
  fns : (string, fn) Hashtbl.t;
  globals : (tvar, sv) List.Assoc.t;  (** pure top-level values *)
  demanded : (string, Predicate.fixpoint * sort_env_list * Formula.t) Hashtbl.t;
  queue : (unit -> unit) Queue.t;
  mutable order : string list;  (** predicate names in order of demand *)
  mutable inst : sort_subst;
      (** the instance of the function whose body is being built: the
          sorts inside a polymorphic function's body are read under it *)
}

let is_unit s = Datatype.is_unit_sort s

let value_sort what s =
  if Stdlib.( = ) s T_int.SInt || Stdlib.( = ) s T_bool.SBool || is_unit s then
    s
  else refuse "[buchi] %s of sort %s" what (Term.str_of_sort s)

(* a sort a top-level function's signature may hold: a value sort, or a
   sort variable of a polymorphic function, fixed per call ([instance]) *)
let sig_sort what s =
  match s with Sort.SVar _ -> s | _ -> value_sort what s

(* the copy of [f] for the sorts of the arguments of a call ([r]: the
   result's term, when the value is asked), named after the instance *)
let instance ?(unit_result = true) f args r =
  let sub =
    List.fold (List.zip_exn f.params args) ~init:Map.Poly.empty
      ~f:(fun sub ((_, ps), a) ->
        match ps with
        | Sort.SVar v when not (Map.Poly.mem sub v) ->
            let s =
              match a with
              | T t -> Term.sort_of t
              | U -> Datatype.mk_unit_sort ()
              | Partial _ | PrimP _ | Clo _ ->
                  refuse "[buchi] a function value in a data position"
            in
            Map.Poly.set sub ~key:v ~data:s
        | _ -> sub)
  in
  let sub =
    match (f.result, r) with
    | Sort.SVar v, Some t when not (Map.Poly.mem sub v) ->
        Map.Poly.set sub ~key:v ~data:(Term.sort_of t)
    | Sort.SVar v, None when unit_result && not (Map.Poly.mem sub v) ->
        Map.Poly.set sub ~key:v ~data:(Datatype.mk_unit_sort ())
    | _ -> sub
  in
  if Map.Poly.is_empty sub then f
  else
    let srt = Term.subst_sorts_sort sub in
    let params = List.map f.params ~f:(fun (x, s) -> (x, srt s)) in
    let result = srt f.result in
    {
      f with
      fname =
        String.concat ~sep:"_"
          (f.fname
          :: List.map (params @ [ (Ident.Tvar "result", result) ]) ~f:(fun (_, s) ->
              match s with
              | Sort.SVar _ -> "any"
              | s -> Term.str_of_sort (value_sort "an instance" s)));
      params;
      result;
      inst = sub;
    }

let fresh s =
  if is_unit s then (None, U)
  else
    let x = Ident.mk_fresh_tvar ~prefix:(Some "bv") () in
    (Some (x, s), T (Term.mk_var x s))

let exists_opt xo phi =
  match xo with None -> phi | Some x -> Formula.mk_exists [ x ] phi

let fml_of_bool = function
  | T t -> Formula.mk_atom (Atom.of_bool_term t)
  | _ -> refuse "[buchi] a condition that is not a Boolean"

let term_of = function
  | T t -> t
  | U | Partial _ | PrimP _ | Clo _ ->
      refuse "[buchi] a function value in a data position"

let prim p ts =
  let b phi = T_bool.of_formula phi in
  match (p, ts) with
  | "IAdd", [ a; c ] -> T_int.mk_add a c
  | "ISub", [ a; c ] -> T_int.mk_sub a c
  | "IMul", [ a; c ] -> T_int.mk_mul a c
  | "INeg", [ a ] -> T_int.mk_neg a
  | "IEq", [ a; c ] -> b (Formula.eq a c)
  | "INeq", [ a; c ] -> b (Formula.neq a c)
  | "ILt", [ a; c ] -> b (Formula.lt a c)
  | "ILe", [ a; c ] -> b (Formula.leq a c)
  | "IGt", [ a; c ] -> b (Formula.gt a c)
  | "IGe", [ a; c ] -> b (Formula.geq a c)
  | ("Not" | "And" | "Or" | "Imply" | "Iff" | "Xor"), _ -> (
      let f t = Formula.mk_atom (Atom.of_bool_term t) in
      match (p, ts) with
      | "Not", [ a ] -> b (Formula.mk_neg (f a))
      | "And", [ a; c ] -> b (Formula.mk_and (f a) (f c))
      | "Or", [ a; c ] -> b (Formula.mk_or (f a) (f c))
      | "Imply", [ a; c ] -> b (Formula.mk_imply (f a) (f c))
      | "Iff", [ a; c ] -> b (Formula.mk_iff (f a) (f c))
      | "Xor", [ a; c ] -> b (Formula.mk_neg (Formula.mk_iff (f a) (f c)))
      | _ -> refuse "[buchi] primitive %s" p)
  | _ -> refuse "[buchi] primitive %s" p

let rec eval st env = function
  | Var (x, _) -> (
      match List.Assoc.find env x ~equal:Ident.tvar_equal with
      | Some v -> v
      | None -> (
          match List.Assoc.find st.globals x ~equal:Ident.tvar_equal with
          | Some v -> v
          | None -> (
              match Hashtbl.find st.fns (Ident.name_of_tvar x) with
              | Some f -> Partial (f, [])
              | None -> refuse "[buchi] free variable %s" (Ident.name_of_tvar x)
              )))
  | Const (Bool b) -> T (T_bool.make b)
  | Const (Int n) -> T (T_int.mk_int n)
  | Const Unit -> U
  | Const (Prim p) -> PrimP (p, [])
  | Fun (b, m) -> Clo (b, m, env)
  | Tuple _ -> refuse "[buchi] a tuple"

and apply st env v w =
  match eval st env v with
  | PrimP (p, ts) ->
      let ts = ts @ [ term_of (eval st env w) ] in
      if List.length ts >= arity_of_prim p then `Pure (T (prim p ts))
      else `Pure (PrimP (p, ts))
  | Partial (f, args) ->
      let args = args @ [ eval st env w ] in
      if List.length args = List.length f.params then `Call (f, args)
      else `Pure (Partial (f, args))
  | Clo (b, m, cenv) -> `Body ((b.var, eval st env w) :: cenv, m)
  | T _ | U -> refuse "[buchi] application of a non-function"

(* the arguments of a full application, unit ones dropped *)
let data_args f args =
  List.filter_map (List.zip_exn f.params args) ~f:(fun ((_, s), a) ->
      if is_unit s then None else Some (term_of a))

let data_params f =
  List.filter f.params ~f:(fun (_, s) -> not (is_unit s))

(** {2 Predicates} *)

let sanitize s =
  String.map s ~f:(fun c -> if Char.is_alphanum c || Char.equal c '_' then c else '_')

let bstr b = if b then "t" else "f"

(* the result parameter of a [Fin] predicate; the elaboration's and the
   program's names never end in two underscores *)
let ret_var = Ident.Tvar "ret__"

let rec fin_pred st f q b q' args r =
  let name = sprintf "Fin_%s_%d%s%d" (sanitize f.fname) q (bstr b) q' in
  let rparam, rarg =
    match r with
    | Some t when not (is_unit f.result) -> ([ (ret_var, f.result) ], [ t ])
    | _ -> ([], [])
  in
  demand st name (fun () ->
      st.inst <- f.inst;
      let rv =
        if is_unit f.result then None
        else Some (Term.mk_var ret_var f.result)
      in
      let env = List.map f.params ~f:(fun (x, s) ->
          (x, if is_unit s then U else T (Term.mk_var x s)))
      in
      (Predicate.Mu, data_params f @ rparam, fin st env f.body (q, b, q') rv));
  let params = data_params f @ rparam in
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar name) (List.map params ~f:snd)
       (data_args f args @ rarg))

and inf_pred st f q b args =
  let name = sprintf "Inf_%s_%d%s" (sanitize f.fname) q (bstr b) in
  demand st name (fun () ->
      st.inst <- f.inst;
      let env = List.map f.params ~f:(fun (x, s) ->
          (x, if is_unit s then U else T (Term.mk_var x s)))
      in
      ( (if b then Predicate.Nu else Predicate.Mu),
        data_params f,
        inf st env f.body (q, false) ));
  let params = data_params f in
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar name) (List.map params ~f:snd)
       (data_args f args))

and demand st name build =
  if not (Hashtbl.mem st.demanded name) then (
    (* a placeholder first, so that a recursive demand does not rebuild *)
    Hashtbl.set st.demanded ~key:name ~data:(Predicate.Mu, [], Formula.mk_true ());
    st.order <- st.order @ [ name ];
    Queue.enqueue st.queue (fun () ->
        let kind, params, body = build () in
        st.inst <- Map.Poly.empty;
        Hashtbl.set st.demanded ~key:name ~data:(kind, params, body)))

(* a full call of [f]: tau at its entry, then its summary *)
and call_fin st f args (q, b, q') r =
  let f = instance f args r in
  Formula.or_of
  @@ List.concat_map (alt st.aut q) ~f:(fun (s, c) ->
      List.filter_map [ false; true ] ~f:(fun b2 ->
          if Bool.equal (c || b2) b then Some (fin_pred st f s b2 q' args r)
          else None))

and call_inf st f args (q, b) =
  let f = instance ~unit_result:false f args None in
  Formula.or_of
  @@ List.map (alt st.aut q) ~f:(fun (s, c) -> inf_pred st f s (b || c) args)

and ret r v =
  match (r, v) with
  | None, _ | _, U -> Formula.mk_true ()
  | Some t, v -> Formula.eq t (term_of v)

(* a computation that returns a value without any step of the automaton *)
and pure_of st env m =
  match m.desc with
  | Return v -> Some (eval st env v)
  | App (v, w) -> (
      match apply st env v w with
      | `Pure sv -> Some sv
      | `Call _ | `Body _ -> None)
  | _ -> None

(* a failure at [q] emits the event [fail] and ends the run, which the
   padding then continues *)
and fails_accepted a q =
  List.exists (step_event a q fail_event) ~f:(fun s -> a.acc_tau.(base a s))

(* the states a terminating run of [m] can end in from [q]: an operation's
   successors, else every state (an optimisation only: [fin] is false for
   any other) *)
and mid_states a q (m : comp) =
  match m.desc with
  | Op (e, _, _) | Event e -> step_event a q e
  | _ -> states a

(* [fin st env m (q, b, q') r]: some terminating run of [m] moves the
   automaton from [q] to [q'], visiting an accepting state iff [b], and
   returns [r] ([None]: the value is not asked) *)
and fin st env m (q, b, q') r =
  let a = st.aut in
  let empty () = q = q' && not b in
  match m.desc with
  | Return _ | App _ when Option.is_some (pure_of st env m) ->
      if empty () then ret r (Option.value_exn (pure_of st env m))
      else Formula.mk_false ()
  | App (v, w) -> (
      match apply st env v w with
      | `Call (f, args) -> call_fin st f args (q, b, q') r
      | `Body (env', m') -> fin st env' m' (q, b, q') r
      | `Pure _ -> assert false)
  | Return _ -> assert false
  | Let (x, m1, m2) -> (
      match pure_of st env m1 with
      | Some sv -> fin st ((x.var, sv) :: env) m2 (q, b, q') r
      | None ->
          let s1 =
            value_sort "a let-bound value"
              (Term.subst_sorts_sort st.inst m1.ty.val_type)
          in
          Formula.or_of
          @@ List.concat_map (mid_states a q m1) ~f:(fun q'' ->
              List.concat_map [ false; true ] ~f:(fun b1 ->
                  List.filter_map [ false; true ] ~f:(fun b2 ->
                      if Bool.equal (b1 || b2) b then
                        let xo, xv = fresh s1 in
                        let xr = match xv with T t -> Some t | _ -> None in
                        Some
                          (exists_opt xo
                             (Formula.and_of
                                [
                                  fin st env m1 (q, b1, q'') xr;
                                  fin st ((x.var, xv) :: env) m2 (q'', b2, q') r;
                                ]))
                      else None))))
  | If (v, m1, m2) ->
      let c = fml_of_bool (eval st env v) in
      Formula.or_of
        [
          Formula.and_of [ c; fin st env m1 (q, b, q') r ];
          Formula.and_of [ Formula.mk_neg c; fin st env m2 (q, b, q') r ];
        ]
  | Assert v ->
      if empty () then fml_of_bool (eval st env v) else Formula.mk_false ()
  | Fail -> Formula.mk_false ()
  | Op (e, _, _) | Event e ->
      (* the result is any value the environment answers *)
      if
        List.mem (step_event a q e) q' ~equal:Int.equal
        && Bool.equal b (is_final a q')
      then Formula.mk_true ()
      else Formula.mk_false ()
  | Rand _ -> if empty () then Formula.mk_true () else Formula.mk_false ()
  | Handle _ -> refuse "[buchi] a handler (the fragment has none)"

(* [inf st env m (q, b)]: some infinite run of [m] is accepted from [q], [b]
   saying whether an accepting state was visited since the enclosing call *)
and inf st env m (q, b) =
  let a = st.aut in
  match m.desc with
  | Return _ | Op _ | Event _ | Rand _ -> Formula.mk_false ()
  | App (v, w) -> (
      match apply st env v w with
      | `Call (f, args) -> call_inf st f args (q, b)
      | `Body (env', m') -> inf st env' m' (q, b)
      | `Pure _ -> Formula.mk_false ())
  | Let (x, m1, m2) -> (
      match pure_of st env m1 with
      | Some sv -> inf st ((x.var, sv) :: env) m2 (q, b)
      | None ->
          let s1 =
            value_sort "a let-bound value"
              (Term.subst_sorts_sort st.inst m1.ty.val_type)
          in
          Formula.or_of
            (inf st env m1 (q, b)
            :: List.concat_map (mid_states a q m1) ~f:(fun q'' ->
                List.map [ false; true ] ~f:(fun b' ->
                    let xo, xv = fresh s1 in
                    let xr = match xv with T t -> Some t | _ -> None in
                    exists_opt xo
                      (Formula.and_of
                         [
                           fin st env m1 (q, b', q'') xr;
                           inf st ((x.var, xv) :: env) m2 (q'', b || b');
                         ])))))
  | If (v, m1, m2) ->
      let c = fml_of_bool (eval st env v) in
      Formula.or_of
        [
          Formula.and_of [ c; inf st env m1 (q, b) ];
          Formula.and_of [ Formula.mk_neg c; inf st env m2 (q, b) ];
        ]
  | Assert v ->
      if fails_accepted a q then Formula.mk_neg (fml_of_bool (eval st env v))
      else Formula.mk_false ()
  | Fail -> if fails_accepted a q then Formula.mk_true () else Formula.mk_false ()
  | Handle _ -> refuse "[buchi] a handler (the fragment has none)"

(** {2 The problem} *)

(* a top-level function: its parameters and result, read off its sort *)
let fn_of_item (it : item) =
  let rec params (m : comp) acc =
    match (m.desc, m.ty.val_type) with
    | Return (Fun (b, body)), Sort.SArrow (s, c) ->
        let s = sig_sort "a parameter" s in
        ignore c;
        params body ((b.var, s) :: acc)
    | _ -> (List.rev acc, m)
  in
  let ps, body = params it.body [] in
  if List.is_empty ps then None
  else
    Some
      {
        fname = Ident.name_of_tvar it.name;
        params = ps;
        result = sig_sort "a result" body.ty.val_type;
        body;
        inst = Map.Poly.empty;
      }

let events_of_program (prog : program) =
  let rec c acc (m : comp) =
    match m.desc with
    | Op (o, _, _) | Event o -> o :: acc
    | Let (_, m1, m2) | If (_, m1, m2) -> c (c acc m1) m2
    | Return (Fun (_, m)) -> c acc m
    | Handle (h, m) ->
        List.fold h.clauses ~init:(c (c acc (snd h.ret)) m) ~f:(fun acc cl ->
            c acc cl.body)
    | _ -> acc
  in
  let ops =
    fail_event
    :: (match prog.eff_ops with Some l -> List.map l ~f:fst | None -> [])
  in
  List.fold prog.items ~init:ops ~f:(fun acc it -> c acc it.body)

let problem ~print (prog : program) ~ltl =
  let aut, atoms = aut_of_ltl ~print ltl in
  let known = events_of_program prog in
  List.iter atoms ~f:(fun e ->
      if not (List.mem known e ~equal:String.equal) then
        refuse "[buchi] the formula's atom %s names no operation or event" e);
  let fns = Hashtbl.create (module String) in
  let globals = ref [] in
  let main = ref None in
  List.iter prog.items ~f:(fun it ->
      let name = Ident.name_of_tvar it.name in
      match fn_of_item it with
      | Some f when it.is_pure ->
          Hashtbl.set fns ~key:name ~data:f;
          if String.equal name "main" then main := Some (`Fn f)
      | _ when String.equal name "main" -> main := Some (`Body it.body)
      | _ when it.is_pure -> (
          match it.body.desc with
          | Return v -> globals := (it.name, v) :: !globals
          | _ -> refuse "[buchi] the pure item %s" name)
      | _ -> refuse "[buchi] the impure item %s (only main may run)" name);
  let st =
    {
      aut;
      fns;
      globals = [];
      demanded = Hashtbl.create (module String);
      queue = Queue.create ();
      order = [];
      inst = Map.Poly.empty;
    }
  in
  let st =
    {
      st with
      globals =
        List.rev_map !globals ~f:(fun (x, v) -> (x, eval st [] v));
    }
  in
  let entry =
    match !main with
    | Some (`Fn f) -> f
    | Some (`Body body) ->
        (* the run of an impure [main]: a function of no data parameter *)
        let f =
          {
            fname = "main";
            params = [ (Ident.Tvar "main_unit", Datatype.mk_unit_sort ()) ];
            result = value_sort "main's result" body.ty.val_type;
            body;
            inst = Map.Poly.empty;
          }
        in
        Hashtbl.set fns ~key:"main" ~data:f;
        f
    | None -> refuse "[buchi] no item main"
  in
  List.iter entry.params ~f:(fun (_, s) -> ignore (value_sort "main's parameter" s));
  let xs =
    List.map (data_params entry) ~f:(fun (_, s) ->
        (Ident.mk_fresh_tvar ~prefix:(Some "init") (), s))
  in
  let args =
    let it = ref xs in
    List.map entry.params ~f:(fun (_, s) ->
        if is_unit s then U
        else
          match !it with
          | (x, s) :: rest ->
              it := rest;
              T (Term.mk_var x s)
          | [] -> assert false)
  in
  (* footnote 6 of the paper with its call letter read as tau: a run of main
     that returns continues with the no-event letter forever *)
  let query =
    Formula.mk_exists_if_bounded xs
    @@ Formula.or_of
    @@ List.map (alt aut aut.init) ~f:(fun (s, c) ->
        Formula.or_of
          (inf_pred st entry s c args
          :: List.concat_map (states aut) ~f:(fun q' ->
              if aut.acc_tau.(base aut q') then
                List.map [ false; true ] ~f:(fun b ->
                    let ro, rv = fresh entry.result in
                    let rt = match rv with T t -> Some t | _ -> None in
                    exists_opt ro (fin_pred st entry s b q' args rt))
              else [])))
  in
  while not (Queue.is_empty st.queue) do
    (Queue.dequeue_exn st.queue) ()
  done;
  let preds =
    List.map st.order ~f:(fun name ->
        let kind, params, body = Hashtbl.find_exn st.demanded name in
        MuCLP.Pred.make kind (Ident.Pvar name) params body)
  in
  let outer, inner =
    List.partition_tf preds ~f:(fun p -> Stdlib.( = ) p.kind Predicate.Nu)
  in
  let existential = MuCLP.Problem.make (outer @ inner) query in
  print
  @@ lazy
       (sprintf "[buchi] the existential problem:\n%s"
          (MuCLP.Problem.str_of existential));
  MuCLP.Util.get_dual existential
