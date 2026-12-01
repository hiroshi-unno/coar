(* Abstract syntax of pGCL, the probabilistic guarded command language, and
   its reduction to QFL.  A program has declared variables and constants,
   statements (assignment, conditional, loop, probabilistic choice weighted
   by an expression, observation, cost ticks) and a query: an expected
   value, a probability, or a bound on an expected value, on an expected
   runtime or on a higher moment of the runtime.  [Program.wpt] is the
   weakest-preexpectation transformer: it
   returns the query's preexpectation as a real-valued term together with
   one least-fixpoint equation per loop, the input of the QFL solver.  An
   observation that fails contributes a given value, 0 unless [Util]'s
   reduction of a conditional expectation asks for another; cost ticks are
   ignored by [wp] and counted by the expected-runtime transformer [ert]
   ([Program.wpt ~ert:true]), and their higher moments by
   [Program.wpt_moment]; and the bounded [LOOP] statement
   [loop(n) { S }] is unrolled into [n] copies of [S]. *)
open Core
open Common.Ext
open Ast.LogicOld
open Ast
open QFL

module PredSet = struct
  module PredOrd = struct
    type t = Pred.t

    let compare p1 p2 = String.compare (Pred.str_of p1) (Pred.str_of p2)
  end

  module S = Stdlib.Set.Make (PredOrd)
  include S
end

module rec EquationSystem : sig
  type t = { qf : Term.t; equations : PredSet.t }

  val typeinf : print:(string lazy_t -> unit) -> Program.t -> t -> t
  val str_of : t -> string
  val simplify : t -> t
  val normalize : t -> t
end = struct
  type t = { qf : Term.t; equations : PredSet.t }

  let typeinf ~print pgcl eqs =
    {
      qf =
        Typeinf.typeinf_term ~print ~default:(Some T_real.SReal)
          ~senv:(Map.Poly.of_alist_exn @@ Program.sort_env_list_of_decls pgcl)
          eqs.qf;
      equations =
        PredSet.map
          (fun pred ->
            {
              pred with
              body =
                Typeinf.typeinf_term ~print ~default:(Some T_real.SReal)
                  ~senv:
                    (Map.Poly.of_alist_exn
                    @@ Program.sort_env_list_of_decls pgcl)
                  pred.body;
            })
          eqs.equations;
    }

  let str_of (eqs : t) =
    sprintf "QF: %s\nEquations:\n%s" (Term.str_of eqs.qf)
      (String.concat ~sep:"\n"
         (List.map ~f:Pred.str_of (PredSet.elements eqs.equations)))

  let simplify (eqs : t) : t =
    {
      qf = Evaluator.simplify_term eqs.qf;
      equations = PredSet.map Pred.simplify eqs.equations;
    }

  (* [mentions names t]: [t] applies a function of [names] somewhere, under
     a binder's lambda included *)
  let mentions names t =
    Set.exists (Term.funsyms_of t) ~f:(function
      | FVar (x, _, _) -> Set.mem names x
      | _ -> false)

  let is_negative_literal = function
    | Term.FunApp (T_real.Real q, [], _) -> Q.(q < zero)
    | Term.FunApp (T_int.Int n, [], _) -> Z.(lt n zero)
    | _ -> false

  (* [negates names t]: some subterm of [t] negates a term that applies a
     function of [names]: subtracts it, negates it, or multiplies it by a
     negative literal *)
  let rec negates names = function
    | Term.Var _ -> false
    | Term.LetTerm (_, _, def, body, _) ->
        negates names def || negates names body
    | Term.FunApp (fsym, args, _) -> (
        List.exists args ~f:(negates names)
        ||
        match (fsym, args) with
        | (T_real.RNeg | T_num.NNeg _ | T_int.Neg), [ a ] -> mentions names a
        | (T_real.RSub | T_num.NSub _ | T_int.Sub), [ _; b ] ->
            mentions names b
        | (T_real.RMul | T_num.NMul _ | T_int.Mul), [ a; b ] ->
            (is_negative_literal a && mentions names b)
            || (is_negative_literal b && mentions names a)
        | _ -> false)

  (* [normalize_in_grammar names t]: a term equal to [t] at every state, in
     the linear normal form of [Normalizer.normalize_term] wherever that form
     negates no application of an unknown (a function of [names]).

     Contract.  Returns [Normalizer.normalize_term t] itself when [t]
     applies no unknown or that normal form [negates] none, so a term whose
     normal form keeps its unknowns positive is reduced exactly as by the
     plain normal form.  Otherwise each argument of [t]'s outermost operator
     is treated the same way and the operator is kept: an unknown that [t]
     does not negate is not negated in the result, and an unknown under a
     subtraction in [t] stays there (an input outside the grammar is still
     refused by the QFL checker, never made to look as if it were in it).
     The unknowns are [FVar] applications (a loop's function, a named
     continuation); [min], [max] and the integral and sampling binders are
     walked into as ordinary applications.

     Why: the normal form is a polynomial, which distributes a product over
     a sum.  The weakest preexpectation of a choice whose weight [w] is over
     program variables is [w * F + (1 - w) * G], in QFL's grammar ([t * F]
     with [t] non-negative: [1 - w] is, wherever the choice is taken, since
     the reduction tests [0 <= w <= 1] around it).  Distributed, [(1 - w) *
     G] becomes [G - G * w], an unknown under a subtraction, which the
     grammar does not contain and the QFL checker refuses.  A closed weight
     is folded to two literals before this point ([Program.weights]), so its
     choice never needs the fallback. *)
  let rec normalize_in_grammar names t =
    let n = Normalizer.normalize_term t in
    if not (mentions names t && negates names n) then n
    else
      match t with
      | Term.Var _ -> n
      | Term.LetTerm (var, sort, def, body, info) ->
          Term.mk_let_term ~info var sort
            (normalize_in_grammar names def)
            (normalize_in_grammar names body)
      | Term.FunApp (fsym, args, info) ->
          Term.mk_fsym_app ~info fsym
            (List.map args ~f:(normalize_in_grammar names))

  (* the unknowns of a system are the functions its equations define *)
  let normalize (eqs : t) : t =
    let names =
      Set.Poly.of_list
        (List.map (PredSet.elements eqs.equations) ~f:(fun (p : Pred.t) ->
             p.name))
    in
    {
      qf = normalize_in_grammar names eqs.qf;
      equations =
        PredSet.map (Pred.map (normalize_in_grammar names)) eqs.equations;
    }
end

and Statement : sig
  type t =
    | IF of Formula.t * t * t
    | WHILE of Formula.t * t
    | LOOP of Term.t * t
    | ASSIGN of Ident.tvar * Term.t
    | COMPOUND of t * t
    | CHOICE of Term.t * t * t
    | NDCHOICE of t * t
    | SAMPLE of Ident.tvar * string * Term.t list
    | TICK of Term.t
    | OBSERVE of Formula.t
    | SKIP
    | EVENT of string
        (** emits a letter of the property's alphabet; no effect on the state *)
    | UNIFORM of Ident.tvar * Term.t * Term.t
        (** draws the variable uniformly from the interval [a, b] *)
    | CHOOSE of Ident.tvar * Term.t * Term.t * bool
        (** [CHOOSE (x, a, b, angelic)]: chooses the real variable [x] from
            the interval [a, b], against the query's claim ([angelic] false,
            as a nondeterministic choice is resolved) or in its favour *)

  val is_if : t -> bool
  val is_while : t -> bool
  val is_loop : t -> bool
  val is_assign : t -> bool
  val is_compound : t -> bool
  val is_choice : t -> bool
  val is_tick : t -> bool
  val is_observe : t -> bool
  val is_skip : t -> bool
  val mk_if : Formula.t -> t -> t -> t
  val mk_while : Formula.t -> t -> t
  val mk_loop : Term.t -> t -> t
  val mk_assign : Ident.tvar -> Term.t -> t
  val mk_compound : t -> t -> t
  val mk_choice : Term.t -> t -> t -> t
  val mk_ndchoice : t -> t -> t
  val mk_sample : Ident.tvar -> string -> Term.t list -> t
  val mk_tick : Term.t -> t
  val mk_observe : Formula.t -> t
  val mk_skip : unit -> t
  val mk_event : string -> t
  val mk_uniform : Ident.tvar -> Term.t -> Term.t -> t
  val mk_choose : Ident.tvar -> Term.t -> Term.t -> angelic:bool -> t
  val let_if : t -> Formula.t * t * t
  val let_loop : t -> Term.t * t
  val let_assign : t -> Ident.tvar * Term.t
  val let_compound : t -> t * t
  val string_of : ?indent:int -> t -> string
  val subst : TermSubst.t -> t -> t
  val get_inner_statements : t -> t list
  val get_read_vars : t -> Variables.t
  val of_statements : t list -> t
end = struct
  type t =
    | IF of Formula.t * t * t
    | WHILE of Formula.t * t
    | LOOP of Term.t * t
    | ASSIGN of Ident.tvar * Term.t
    | COMPOUND of t * t
    | CHOICE of Term.t * t * t
    | NDCHOICE of t * t
    | SAMPLE of Ident.tvar * string * Term.t list
    | TICK of Term.t
    | OBSERVE of Formula.t
    | SKIP
    | EVENT of string
        (** emits a letter of the property's alphabet; no effect on the state *)
    | UNIFORM of Ident.tvar * Term.t * Term.t
        (** draws the variable uniformly from the interval [a, b] *)
    | CHOOSE of Ident.tvar * Term.t * Term.t * bool
        (** [CHOOSE (x, a, b, angelic)]: chooses the real variable [x] from
            the interval [a, b], against the query's claim ([angelic] false,
            as a nondeterministic choice is resolved) or in its favour *)

  let is_if = function IF _ -> true | _ -> false
  let is_while = function WHILE _ -> true | _ -> false
  let is_loop = function LOOP _ -> true | _ -> false
  let is_assign = function ASSIGN _ -> true | _ -> false
  let is_compound = function COMPOUND _ -> true | _ -> false
  let is_choice = function CHOICE _ -> true | _ -> false
  let is_tick = function TICK _ -> true | _ -> false
  let is_observe = function OBSERVE _ -> true | _ -> false
  let is_skip = function SKIP -> true | _ -> false
  let mk_if cond_fml t_stmt f_stmt = IF (cond_fml, t_stmt, f_stmt)
  let mk_while cond_fml body_stmt = WHILE (cond_fml, body_stmt)
  let mk_loop n stmt = LOOP (n, stmt)
  let mk_assign varname term = ASSIGN (varname, term)
  let mk_compound stmt1 stmt2 = COMPOUND (stmt1, stmt2)
  let mk_choice cond stmt1 stmt2 = CHOICE (cond, stmt1, stmt2)
  let mk_ndchoice stmt1 stmt2 = NDCHOICE (stmt1, stmt2)
  let mk_sample varname dist params = SAMPLE (varname, dist, params)
  let mk_tick expr = TICK expr
  let mk_observe fml = OBSERVE fml
  let mk_skip () = SKIP
  let mk_event a = EVENT a
  let mk_uniform x lo hi = UNIFORM (x, lo, hi)
  let mk_choose x lo hi ~angelic = CHOOSE (x, lo, hi, angelic)

  let let_if = function
    | IF (cond_fml, t_stmt, f_stmt) -> (cond_fml, t_stmt, f_stmt)
    | _ -> assert false

  let let_loop = function LOOP (n, stmt) -> (n, stmt) | _ -> assert false

  let let_assign = function
    | ASSIGN (varname, term) -> (varname, term)
    | _ -> assert false

  let let_compound = function
    | COMPOUND (stmt1, stmt2) -> (stmt1, stmt2)
    | _ -> assert false

  let _varname_of_assign = function
    | ASSIGN (varname, t) -> (varname, Term.sort_of t)
    | _ -> assert false

  let make_indent indent = String.make indent ' '
  let _string_of_args = String.concat_map_list ~sep:", " ~f:Term.str_of

  let rec string_of ?(indent = 0) = function
    | IF (cond_fml, t_stmt, f_stmt) ->
        if is_skip f_stmt then
          sprintf "%sif (%s) {\n%s\n%s}" (make_indent indent)
            (Formula.str_of cond_fml)
            (string_of ~indent:(indent + 2) t_stmt)
            (make_indent indent)
        else
          sprintf "%sif (%s) {\n%s\n%s}\n%selse {\n%s\n%s}" (make_indent indent)
            (Formula.str_of cond_fml)
            (string_of ~indent:(indent + 2) t_stmt)
            (make_indent indent) (make_indent indent)
            (string_of ~indent:(indent + 2) f_stmt)
            (make_indent indent)
    | WHILE (cond_fml, body_stmt) ->
        sprintf "%swhile (%s) {\n%s\n%s}" (make_indent indent)
          (Formula.str_of cond_fml)
          (string_of ~indent:(indent + 2) body_stmt)
          (make_indent indent)
    | LOOP (n, stmt) ->
        sprintf "%sloop (%s) {\n%s\n%s}" (make_indent indent) (Term.str_of n)
          (string_of ~indent:(indent + 2) stmt)
          (make_indent indent)
    | ASSIGN (varname, term) ->
        sprintf "%s%s := %s;" (make_indent indent)
          (Ident.str_of_tvar varname)
          (Term.str_of term)
    | COMPOUND (stmt1, stmt2) ->
        sprintf "%s\n%s" (string_of ~indent stmt1) (string_of ~indent stmt2)
    | CHOICE (cond, stmt1, stmt2) ->
        sprintf "%s{\n%s\n%s}[%s]{\n%s\n%s}" (make_indent indent)
          (string_of ~indent:(indent + 2) stmt1)
          (make_indent indent) (Term.str_of cond)
          (string_of ~indent:(indent + 2) stmt2)
          (make_indent indent)
    | NDCHOICE (stmt1, stmt2) ->
        sprintf "%s{\n%s\n%s}[]{\n%s\n%s}" (make_indent indent)
          (string_of ~indent:(indent + 2) stmt1)
          (make_indent indent)
          (string_of ~indent:(indent + 2) stmt2)
          (make_indent indent)
    | SAMPLE (varname, dist, params) ->
        sprintf "%s%s := %s(%s);" (make_indent indent)
          (Ident.str_of_tvar varname)
          dist
          (String.concat_map_list ~sep:", " params ~f:Term.str_of)
    | TICK expr -> sprintf "%stick(%s);" (make_indent indent) (Term.str_of expr)
    | OBSERVE fml ->
        sprintf "%sobserve(%s);" (make_indent indent) (Formula.str_of fml)
    | SKIP -> sprintf "%sskip;" (make_indent indent)
    | EVENT a -> sprintf "%sevent(%s);" (make_indent indent) a
    | UNIFORM (x, lo, hi) ->
        sprintf "%s%s := unif_c(%s, %s);" (make_indent indent)
          (Ident.str_of_tvar x) (Term.str_of lo) (Term.str_of hi)
    | CHOOSE (x, lo, hi, angelic) ->
        sprintf "%s%s := %s(%s, %s);" (make_indent indent)
          (Ident.str_of_tvar x)
          (if angelic then "angelic" else "demonic")
          (Term.str_of lo) (Term.str_of hi)

  let _subst_args sub = List.map ~f:(Term.subst sub)

  let rec subst sub stmt =
    match stmt with
    | IF (cond_fml, t_stmt, f_stmt) ->
        let t_stmt = subst sub t_stmt in
        let f_stmt = subst sub f_stmt in
        mk_if (Formula.subst sub cond_fml) t_stmt f_stmt
    | WHILE (cond_fml, body_stmt) ->
        let body_stmt = subst sub body_stmt in
        mk_while (Formula.subst sub cond_fml) body_stmt
    | LOOP (n', stmt') ->
        let n' = Term.subst sub n' in
        let stmt' = subst sub stmt' in
        mk_loop n' stmt'
    | ASSIGN (varname, term) -> mk_assign varname (Term.subst sub term)
    | COMPOUND (stmt1, stmt2) ->
        let stmt1 = subst sub stmt1 in
        let stmt2 = subst sub stmt2 in
        mk_compound stmt1 stmt2
    | CHOICE (cond, stmt1, stmt2) ->
        let stmt1 = subst sub stmt1 in
        let stmt2 = subst sub stmt2 in
        mk_choice (Term.subst sub cond) stmt1 stmt2
    | NDCHOICE (stmt1, stmt2) -> mk_ndchoice (subst sub stmt1) (subst sub stmt2)
    | SAMPLE (varname, dist, params) ->
        mk_sample varname dist (List.map params ~f:(Term.subst sub))
    | TICK expr -> mk_tick (Term.subst sub expr)
    | OBSERVE fml -> mk_observe (Formula.subst sub fml)
    | SKIP | EVENT _ -> stmt
    | UNIFORM (x, lo, hi) -> mk_uniform x (Term.subst sub lo) (Term.subst sub hi)
    | CHOOSE (x, lo, hi, angelic) ->
        mk_choose x (Term.subst sub lo) (Term.subst sub hi) ~angelic

  let get_inner_statements = function
    | IF (_, stmt1, stmt2)
    | COMPOUND (stmt1, stmt2)
    | CHOICE (_, stmt1, stmt2)
    | NDCHOICE (stmt1, stmt2) ->
        [ stmt1; stmt2 ]
    | LOOP (_, stmt) | WHILE (_, stmt) -> [ stmt ]
    | ASSIGN _ | SAMPLE _ | TICK _ | OBSERVE _ | SKIP | EVENT _ | UNIFORM _
    | CHOOSE _ ->
        []

  let rec get_read_vars_rep used_labels = function
    | IF (cond_fml, t_stmt, f_stmt) ->
        let vars1, used_labels = get_read_vars_rep used_labels t_stmt in
        let vars2, used_labels = get_read_vars_rep used_labels f_stmt in
        ( Formula.term_sort_env_of cond_fml
          |> Variables.of_tvarset |> Variables.union vars1
          |> Variables.union vars2,
          used_labels )
    | WHILE (cond_fml, body_stmt) ->
        let vars_body, used_labels = get_read_vars_rep used_labels body_stmt in
        ( Formula.term_sort_env_of cond_fml
          |> Variables.of_tvarset |> Variables.union vars_body,
          used_labels )
    | LOOP (_, stmt') -> get_read_vars_rep used_labels stmt'
    | ASSIGN (_, term) ->
        (Term.term_sort_env_of term |> Variables.of_tvarset, used_labels)
    | COMPOUND (stmt1, stmt2) ->
        let vars1, used_labels = get_read_vars_rep used_labels stmt1 in
        let vars2, used_labels = get_read_vars_rep used_labels stmt2 in
        (Variables.union vars1 vars2, used_labels)
    | CHOICE (cond_expr, t_stmt, f_stmt) ->
        let vars1, used_labels = get_read_vars_rep used_labels t_stmt in
        let vars2, used_labels = get_read_vars_rep used_labels f_stmt in
        ( Term.term_sort_env_of cond_expr
          |> Variables.of_tvarset |> Variables.union vars1
          |> Variables.union vars2,
          used_labels )
    | NDCHOICE (t_stmt, f_stmt) ->
        let vars1, used_labels = get_read_vars_rep used_labels t_stmt in
        let vars2, used_labels = get_read_vars_rep used_labels f_stmt in
        (Variables.union vars1 vars2, used_labels)
    | OBSERVE fml ->
        (Formula.term_sort_env_of fml |> Variables.of_tvarset, used_labels)
    | TICK term ->
        (Term.term_sort_env_of term |> Variables.of_tvarset, used_labels)
    | SAMPLE (_, _, params) ->
        ( Set.Poly.union_list (List.map params ~f:Term.term_sort_env_of)
          |> Variables.of_tvarset,
          used_labels )
    | SKIP | EVENT _ -> (Variables.empty, used_labels)
    | UNIFORM (_, lo, hi) | CHOOSE (_, lo, hi, _) ->
        ( Variables.union
            (Term.term_sort_env_of lo |> Variables.of_tvarset)
            (Term.term_sort_env_of hi |> Variables.of_tvarset),
          used_labels )

  let get_read_vars stmt =
    let vars, _ = get_read_vars_rep Variables.empty stmt in
    vars

  let rec of_statements = function
    | [] -> mk_skip ()
    | stmt :: [] -> stmt
    | stmt :: tail -> mk_compound stmt (of_statements tail)
end

and Program : sig
  (* {
    bounds : sort_env_list;
    left : Formula.t option;
    kind : kind;
    name : Ident.tvar;
    args : Term.t list;
    bound : Term.t;
  } *)

  type const = Ident.tvar * Sort.t * Term.t

  type t = {
    vars : sort_env_list;
    consts : const list;
    nat_vars : Ident.tvar list;
    stmts : Statement.t;
    query : Query.t;
    others : Query.t list;
  }

  val make :
    ?nat_vars:Ident.tvar list ->
    ?others:Query.t list ->
    sort_env_list * const list ->
    Statement.t ->
    Query.t ->
    t

  (** one program per query of [t], in the order written *)
  val split : t -> t list

  val str_of : t -> string
  val sort_env_list_of_decls : t -> sort_env_list
  val typeinf_consts : print:(string lazy_t -> unit) -> t -> const list
  val wpt :
    print:(string lazy_t -> unit) ->
    ?share:bool ->
    ?ert:bool ->
    ?f:Term.t ->
    ?fail:Term.t ->
    ?err:Term.t ->
    ?nd:[ `Min | `Max ] ->
    t ->
    EquationSystem.t

  (** [wpt_moment ~print ~posts pgcl] with [posts = [f; f^2; ...; f^K]]: the
      [K]-th moment of the runtime plus [f] at termination ([K >= 1]), with
      one equation per loop and moment; refuses a nondeterministic choice
      when [K >= 2]; [share] as for [wpt] *)
  val wpt_moment :
    print:(string lazy_t -> unit) ->
    ?share:bool ->
    posts:Term.t list ->
    t ->
    EquationSystem.t
end = struct
  (* {
    bounds : sort_env_list;
    left : Formula.t option;
    kind : kind;
    name : Ident.tvar;
    args : Term.t list;
    bound : Term.t;
  } *)

  type const = Ident.tvar * Sort.t * Term.t

  type t = {
    vars : sort_env_list;
    consts : const list;
    nat_vars : Ident.tvar list;
    stmts : Statement.t;
    query : Query.t;
    others : Query.t list;
        (** the queries written after [query], in order, as the grammar
            built them; every consumer but [split] reads [query] only, so
            the reader splits a program before elaborating it, and a program
            it returns has [others] empty *)
  }

  let make ?(nat_vars = []) ?(others = []) (vars, consts) stmts query =
    { vars; consts; nat_vars; stmts; query; others }

  (* [split pgcl]: one program per query, in the order written, each with
     [others] empty, so that a file asking several bounds on one program is
     several problems *)
  let split pgcl =
    List.map (pgcl.query :: pgcl.others) ~f:(fun query ->
        { pgcl with query; others = [] })

  let sort_env_list_of_decls pgcl =
    pgcl.vars @ (pgcl.consts |> List.map ~f:(fun (var, sort, _) -> (var, sort)))

  (* [typeinf_const ~print senv (var, sort, term)]: the constant with the
     sort its definition has on its own, in [senv] (the declarations and the
     constants before it).  A definition that has none on its own -- one
     that mixes a [nat] variable with an Iverson bracket, which is real, or
     that names a constant declared after it -- is kept as written, with its
     sort open.  Nothing is lost: a constant is a name for its definition,
     [Util.inline_consts] replaces every use by the definition (closing the
     definitions under each other, so the order of declaration does not
     matter), and [Util.elaborate] then gives each use the sorts its context
     requires, reading a mixed expression over the reals.  The sort recorded
     here is only printed.  Before, such a definition stopped the reader
     with an uncaught sort-unification failure ([const bounds := n <= 5 & i
     <= 5;] beside [const invar1 := 1 - ([i=n] * (n+1) * rec_pown_2 + ...)]
     in Caesar's nested-rabin example). *)
  let typeinf_const ~print senv (var, sort, term) =
    let term' =
      match sort with
      | Sort.SVar _ -> (
          try Typeinf.typeinf_term ~print ~default:None ~senv term
          with Failure msg
          when String.is_prefix msg ~prefix:"unification failure" ->
            term)
      | _ -> term
    in
    (var, Term.sort_of term', term')

  let typeinf_consts ~print pgcl =
    let senv acc = Map.Poly.of_alist_exn @@ acc in
    List.fold_left pgcl.consts ~init:(pgcl.vars, [])
      ~f:(fun (acc, consts') const ->
        let const' = typeinf_const ~print (senv acc) const in
        let var, sort, _ = const' in
        ((var, sort) :: acc, const' :: consts'))
    |> snd

  let str_of pgcl =
    sprintf "Decls:%s\nConsts:%s\nStmts:%s"
      (str_of_sort_env_list Term.str_of_sort pgcl.vars)
      (String.concat_map_list ~sep:"\n"
         ~f:(fun (var, sort, term) ->
           sprintf "%s: %s = %s;" (Ident.name_of_tvar var)
             (Term.str_of_sort sort) (Term.str_of term))
         pgcl.consts)
      (Statement.string_of pgcl.stmts)

  (* weakest preexpectation transformer.  [fail] is the value of a run that
     fails an observation: [wp(observe(b), X) = [b] * X + [not b] * fail].
     With [fail = 0] this is the unnormalised [wp] of Olmedo et al. (TOPLAS
     2018); a constant [fail = q >= 0] makes it the expected reward of a run
     that earns [f] when it terminates, [q] when an observation blocks it and
     0 when it diverges, that is [wp(S, f) + q * (1 - wlp(S, 1))], the
     identity the conditional reductions in [Util] rest on.  Every loop is a
     least fixpoint, whatever [fail] is. *)

  (* [guard_weight ~err p e] is the preexpectation of a choice weighted by
     [p] whose rule gives [e] when [p] is a probability.  [p * X + (1 - p) * Y]
     is an expectation transformer only for [0 <= p <= 1]: at a state where a
     weight over program variables lies outside the interval one branch has a
     negative coefficient, and a bound was proved about a program that has no
     such distribution ([E[c] >= 1.5] where every outcome of [c] is 0 or 1,
     with weight 2).  Such a run is an error from which no bound may be
     proved, so it is worth [err] there: [ite(0 <= p <= 1, e, err)].  The
     caller chooses [err] against the claim: 0 for a lower bound, and for an
     upper bound the run is worth +oo, which no term expresses, so the caller
     sets [err = 1] with [f = 0] to obtain the probability of reaching the
     error and makes the upper bound fail wherever it is positive.  Worth 0 an
     error run is a diverging one, whatever [fail] is, so the identities the
     conditional reductions rest on (every run terminates, is blocked or
     diverges) still hold.  A closed weight is refused outside the interval
     before the reduction, so it needs no guard. *)
  let guard_weight ~err p e =
    if Set.is_empty (Term.fvs_of p) then e
    else
      T_bool.mk_if_then_else
        (T_bool.of_formula
           (Formula.and_of
              [
                Formula.geq p (T_real.rzero ()); Formula.leq p (T_real.rone ());
              ]))
        e err

  (* The two weights [p] and [1 - p] of a choice; their sum is 1.  A closed
     weight is folded to two rational literals first, reading [/] as exact
     division (as the weight's range check does).  Left unfolded, [1 - 1/2]
     reaches the linear normaliser while [1/2] is still a division, which
     distributes [(1 - 1/2) * X] into [X - X * 1/2]: an unknown under a
     subtraction, outside the QFL grammar, which the QFL checker refuses for
     every loop whose choice weight is written as a fraction.  A weight over
     program variables keeps the symbolic form, and [EquationSystem.normalize]
     keeps its complement from being distributed over the unknowns. *)
  let weights p =
    let complement p = T_num.mk_nsub (T_real.rone ()) p in
    if not (Set.is_empty (Term.fvs_of p)) then (p, complement p)
    else
      match
        Evaluator.simplify_term
        @@ Typeinf.typeinf_term
             ~print:(fun _ -> ())
             ~default:(Some T_real.SReal) p
      with
      | t when T_real.is_real t ->
          let q = T_real.let_real t in
          (T_real.mk_real q, T_real.mk_real Q.(one - q))
      | _ -> (p, complement p)

  (* [settle t]: [t] with each leading conditional whose condition is closed
     replaced by the branch the condition selects.  A closed condition arises
     when an assignment of a constant reaches a guard ([c := 0] before
     [if (c <= 50)]); its value is the evaluator's, so the result equals [t]
     at every state. *)
  let rec settle t =
    match t with
    | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _)
      when Set.is_empty (Term.fvs_of c) -> (
        let c' = Evaluator.simplify_term c in
        if T_bool.is_true c' then settle a
        else if T_bool.is_false c' then settle b
        else t)
    | _ -> t

  (* [choice_sum p a q b] is [p * a + q * b], the preexpectation of a choice
     with weights [p] and [q] between branches with preexpectations [a] and
     [b], built with the branches' common conditionals outermost: where both
     are conditionals on one condition (syntactically), the result is
     [ite(c, choice_sum p a1 q b1, choice_sum p a2 q b2)], and closed
     conditions are settled first ([settle]).  Exact: [p * ite(c, a1, a2) +
     q * ite(c, b1, b2)] and [ite(c, p * a1 + q * b1, p * a2 + q * b2)] are
     equal at every state, whatever [p] and [q] are.

     Why: the weakest preexpectation of a choice followed by a continuation
     holds one copy of the continuation per branch, each under that branch's
     assignments.  A guard the branches do not assign is the same in every
     copy, so a body of [k] sequential [n]-way choices followed by a
     conditional nest had the nest's guards repeated in [n^k] summands, and
     the simplifier, which lifts a conditional out of a sum without knowing
     the conditions above it, split the same guard again inside each copy:
     on four sequential 4-way choices before an 8-leaf nest (82,187 nodes)
     it did not return in 300 s, while three such choices took 2 s and grew
     the term from 19,411 to 83,620 nodes.  Built this way, each guard is
     tested once above a sum of the branches' leaves, and nothing is left to
     lift.  A branch that is not a conditional on the same condition is
     summed as before. *)
  let rec choice_sum p a q b =
    match (settle a, settle b) with
    | ( Term.FunApp (T_bool.IfThenElse, [ c1; a1; a2 ], info),
        Term.FunApp (T_bool.IfThenElse, [ c2; b1; b2 ], _) )
      when Stdlib.( = ) c1 c2 ->
        Term.mk_fsym_app ~info T_bool.IfThenElse
          [ c1; choice_sum p a1 q b1; choice_sum p a2 q b2 ]
    | a, b -> T_num.mk_nadd (T_num.mk_nmul p a) (T_num.mk_nmul q b)

  (* [share_threshold]: the number of nodes ([Term.ast_size]) the copies of
     a continuation that a branching statement makes may have before the
     continuation is named ([shared_continuation]).  Below it every
     preexpectation is built inline, as it always was.  It is high enough
     that the problems of programs with few sequential choices do not change,
     and low enough that a cart-steering program of 146 choices (eleven-way
     draws in sequence, in a loop guarded on the cart's position) reduces to
     20 equations printed in 78 KB, where the inline reduction did not fit in
     2 GB. *)
  let share_threshold = 10_000

  (* [copies stmt]: an upper bound on the number of copies of a continuation
     [X] that [wp(stmt, X)] holds when nothing is named (saturating at
     [10^6]): one per leaf of the branching statements, multiplied along a
     sequence; a [while] holds [X] once, in its exit branch. *)
  let rec copies (stmt : Statement.t) =
    let sat n = Int.min n 1_000_000 in
    match stmt with
    | IF (_, a, b) | CHOICE (_, a, b) | NDCHOICE (a, b) ->
        sat (copies a + copies b)
    | COMPOUND (a, b) -> sat (copies a * copies b)
    | LOOP (Term.FunApp (T_int.Int n, [], _), b) ->
        let c = copies b in
        let rec power acc k =
          if k <= 0 || acc >= 1_000_000 || c = 1 then acc
          else power (sat (acc * c)) (k - 1)
        in
        if Z.fits_int n then power 1 (Z.to_int n) else 1_000_000
    | LOOP _ | WHILE _ | ASSIGN _ | SAMPLE _ | TICK _ | OBSERVE _ | SKIP
    | EVENT _ | UNIFORM _ | CHOOSE _ ->
        1

  (* [named_continuation pgcl eqs]: [eqs] with [eqs.qf] replaced by
     [G(x1, ..., xn)] over the declared variables and [G(x1, ..., xn) =mu
     eqs.qf] added, [G] fresh; [eqs] itself when [eqs.qf] has a free variable
     that is neither declared nor applied as a function.  Exact by the
     argument given for [shared_continuation] below. *)
  let named_continuation pgcl (eqs : EquationSystem.t) : EquationSystem.t =
    let params = sort_env_list_of_decls pgcl in
    let declared = Set.Poly.of_list (List.map params ~f:fst) in
    let applied =
      Set.Poly.filter_map (Term.funsyms_of eqs.qf) ~f:(function
        | FVar (x, _, _) -> Some x
        | _ -> None)
    in
    if
      not
        (Set.for_all (Term.fvs_of eqs.qf) ~f:(fun x ->
             Set.mem declared x || Set.mem applied x))
    then eqs
    else
      let name = Ident.mk_fresh_tvar () in
      {
        qf = Term.fvar_app_of_senv name params T_real.SReal;
        equations =
          PredSet.add (Pred.make Predicate.Mu name params eqs.qf) eqs.equations;
      }

  (* [shared_continuation ~share pgcl stmt eqs]: [eqs] itself, or, when
     [share] is set and the continuation [eqs.qf] of the branching statement
     [stmt] is to be named, [eqs] with [eqs.qf] replaced by [G(x1, ..., xn)]
     over the declared variables and the equation [G(x1, ..., xn) =mu eqs.qf]
     added, [G] fresh.  The continuation is named when the [copies stmt]
     copies of it would have more than [share_threshold] nodes.

     Why: the rules of a branching statement -- a choice, a conditional, a
     nondeterministic choice -- apply the continuation's preexpectation to
     each branch, and an assignment substitutes into it, so each branch holds
     its own copy of the whole continuation.  A sequence of [k] [n]-way
     choices thus gave a term with [n^k] copies of what follows them.  Where
     the copies hold a conditional whose condition the branches change
     ([x := 61], ..., [x := 81] before [if (c + x <= 100)]), the copies'
     conditions differ, [choice_sum] cannot test them once above the sum, and
     the simplifier, which lifts a conditional out of a sum, multiplied them
     further.  Named, the continuation is one application whose arguments the
     branches substitute into, and the copies a statement makes amount to at
     most [share_threshold] nodes, or to applications.  The bound is on the
     copies, not on the continuation alone: a continuation just under a bound
     of its own, copied into the eleven branches of a draw, still gives the
     simplifier eleven variants of each of its conditionals to multiply.

     Exact: [G] is not recursive (its body is built before [G] exists), every
     equation of a [wpt] system is a least fixpoint, and the least solution
     of a system of least-fixpoint equations is unchanged by naming a subterm
     with a fresh non-recursive equation (Bekic's lemma), so [G]'s solution
     is [eqs.qf] as a function of the declared variables, and every other
     function's solution is what it was.  Requires every free variable of
     [eqs.qf] to be declared, or applied as a function (a loop's, or the
     [min]/[max] of a nondeterministic choice); a continuation that has any
     other is left inline.  [share] is off for the side computations of
     [Util] that read [qf] alone and drop the equations. *)
  let shared_continuation ~share pgcl stmt (eqs : EquationSystem.t) :
      EquationSystem.t =
    let to_name () =
      let n = copies stmt in
      n > 1 && n * Term.ast_size eqs.qf > share_threshold
    in
    if not (share && to_name ()) then eqs else named_continuation pgcl eqs

  (* [applies_unknown_choice t]: some [min] or [max] in [t] (the resolution of
     a nondeterministic choice) has an argument that applies an unknown: a
     function other than [min], [max] and QFL's binders, that is, a loop's
     function, a named continuation or the post-expectation's function *)
  let applies_unknown_choice t =
    let is_choice = function
      | Ident.Tvar ("min" | "max") -> true
      | _ -> false
    in
    let is_binder f =
      List.exists
        [
          QFL.Unif.name;
          QFL.StochBinders.sup_name;
          QFL.StochBinders.inf_name;
          QFL.StochBinders.rnd_name;
        ]
        ~f:(Ident.tvar_equal f)
      || List.exists QFL.Moments.names ~f:(fun d ->
          Ident.tvar_equal f (QFL.Moments.symbol d))
    in
    Set.exists (Term.fvar_apps_of t) ~f:(function
      | Term.FunApp (FVar (m, _, _), args, _) when is_choice m ->
          List.exists args ~f:(fun a ->
              Set.exists (Term.fvar_apps_of a) ~f:(function
                | Term.FunApp (FVar (f, _, _), _, _) ->
                    not (is_choice f || is_binder f)
                | _ -> false))
      | _ -> false)

  (* [choice_outside_integral ~share pgcl eqs]: [eqs] itself, or, when
     [share] is set and the continuation [eqs.qf] of a uniform sample resolves
     a nondeterministic choice over an unknown ([applies_unknown_choice]),
     [named_continuation pgcl eqs]: the continuation as an equation of its
     own, so that the sample's integral [unif r. G(...)] applies [G] and the
     [min] or [max] stays at the top of [G]'s body.

     Why: [wp(x := unif_c(a, b), F)] is [unif r. F[x := a + (b - a) r]], so
     a choice made after the sample ([F] a [min] of two branches) lands under
     the integral.  The bound checker splits a [min] into one constraint per
     argument, which is sound only at the top of a body (the integral of a
     minimum is not the minimum of the integrals), and refuses a [min] under
     an integral that applies an unknown.  A hand-written system writes the
     choice as an equation of its own ([Y x =mu min (...) (...)], applied
     under the integral), which it accepts.  The scheduler still sees the
     sample: [G] is applied at each sampled state, so [unif r. G(...)] is the
     integral of the pointwise minimum, the same value as before.

     Exact: naming a subterm by a fresh non-recursive least-fixpoint equation
     (Bekic's lemma, here plain definition unfolding) leaves every
     function's least solution unchanged, as for [shared_continuation].
     [share] is off for the side computations, which drop the equations; a
     choice is resolved only where [share] is on (they pass no [nd]). *)
  let choice_outside_integral ~share pgcl (eqs : EquationSystem.t) :
      EquationSystem.t =
    if share && applies_unknown_choice eqs.qf then named_continuation pgcl eqs
    else eqs

  (* [tests_sampled x t]: some if-then-else in [t] (outside a formula's own
     connectives) has a condition in which [x] is free together with another
     variable, so that the point where the condition changes, as a function
     of [x], moves with the state *)
  let rec tests_sampled x t =
    match t with
    | Term.Var _ -> false
    | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
        (let vs = Term.fvs_of c in
         Set.mem vs x
         && Set.exists vs ~f:(fun v -> not (Ident.tvar_equal v x)))
        || tests_sampled x a || tests_sampled x b
    | Term.FunApp (_, args, _) -> List.exists args ~f:(tests_sampled x)
    | Term.LetTerm (_, _, d, b, _) -> tests_sampled x d || tests_sampled x b

  (* [applies_unknown t]: [t] applies a function other than [min], [max] and
     QFL's binders: a loop's function, a named continuation or the
     post-expectation's function *)
  let applies_unknown t =
    let known =
      [ Ident.Tvar "min"; Ident.Tvar "max"; QFL.Unif.name;
        QFL.StochBinders.sup_name; QFL.StochBinders.inf_name;
        QFL.StochBinders.rnd_name ]
      @ List.map QFL.Moments.names ~f:QFL.Moments.symbol
    in
    Set.exists (Term.fvar_apps_of t) ~f:(function
      | Term.FunApp (FVar (f, _, _), _, _) ->
          not (List.exists known ~f:(Ident.tvar_equal f))
      | _ -> false)

  (* [sampled_continuation ~share pgcl x eqs]: the continuation [eqs.qf] of
     the sampling statement that draws [x], named ([named_continuation]) when
     [share] is set and it applies an unknown and tests [x] against the state
     in a conditional ([applies_unknown], [tests_sampled]); otherwise
     [choice_outside_integral ~share pgcl eqs].  Named, the sample's binder
     applies [G] at the sampled state and the conditional stays at the top of
     [G]'s body, the form a hand-written system takes ([X x =mu ... unif r.
     Y (x + r) ...] with [Y]'s body the conditional).

     Why: inline, the conditional's condition mentions the binder's variable,
     so a template that follows the input's conditionals over a function's
     arguments has no piece for it, and the integral of the enclosing
     function's piecewise template is taken across breakpoints that move with
     the sampled value and the state: on a random walk whose second draw is
     taken only past a threshold the first draw may cross, the inline form
     gave obligations of degree three in the state and no degree-one
     certificate, while the named form has one.  A condition on [x] alone
     splits the integral at fixed points and is integrated exactly inline;
     naming it only adds a function whose certificate must be searched for
     (a race decided by one draw took 25-34 s named against 0.4 s inline),
     so [tests_sampled] asks for another variable in the condition.

     Exact: [named_continuation] adds a fresh non-recursive least-fixpoint
     equation whose body is [eqs.qf] over the declared variables, so every
     function's least solution is unchanged (Bekic's lemma) and the binder's
     body is the same function of the sampled value.  Requires what
     [named_continuation] requires, and leaves [eqs] as it is otherwise.
     [share] is off for the side computations, which drop the equations. *)
  let sampled_continuation ~share pgcl x (eqs : EquationSystem.t) :
      EquationSystem.t =
    if share && applies_unknown eqs.qf && tests_sampled x eqs.qf then
      named_continuation pgcl eqs
    else choice_outside_integral ~share pgcl eqs

  (* [binomial n i] is the binomial coefficient C(n, i), for [0 <= i <= n] *)
  let rec binomial n i =
    if i = 0 || i = n then 1 else binomial (n - 1) (i - 1) + binomial (n - 1) i

  (* [time_elapse a xs]: the moments of a run's remaining cost before a tick
     of cost [a], given those after it.  [xs] is [[X_1; ...; X_K]], where
     [X_j] is the [j]-th moment [E[R^j]] of what the run pays from after the
     tick; the result's [j]-th element is [E[(a + R)^j]] =
     [a^j + sum_{i = 1..j} C(j, i) * a^(j - i) * X_i] by the binomial
     theorem and the linearity of expectation, the 0-th moment [E[R^0]]
     being 1.  This is the time-elapse function [El_a^{K,j}] of Kura, Urabe
     and Hasuo (Tail Probabilities for Randomized Program Runtimes via
     Martingales for Higher Moments, TACAS 2019, Definition C.5).  For
     [K = 1] the result is [[a + X_1]], built as exactly that sum, so the
     expected-runtime reduction is unchanged.  Requires [a >= 0]: the
     moments then stay in [0, oo]. *)
  let time_elapse a xs =
    let pow n =
      List.reduce_exn (List.init n ~f:(fun _ -> a)) ~f:T_num.mk_nmul
    in
    List.mapi xs ~f:(fun j0 _ ->
        let j = j0 + 1 in
        let summands =
          pow j
          :: List.filter_mapi xs ~f:(fun i0 x ->
                 let i = i0 + 1 in
                 if i > j then None
                 else
                   let t = if i = j then x else T_num.mk_nmul (pow (j - i)) x in
                   let c = binomial j i in
                   Some
                     (if c = 1 then t
                      else T_num.mk_nmul (T_real.mk_real (Q.of_int c)) t))
        in
        List.reduce_exn summands ~f:T_num.mk_nadd)

  (* The transformer works on a vector of preexpectations [qfs], one per
     moment [1..K], sharing one set of equations.  [K = 1] is [wp] and the
     expected-runtime calculus below; [K >= 2] is the moment calculus.

     With [ert] the transformer is a variant of the expected-runtime calculus
     of Kaminski, Katoen, Matheja and Olmedo (ESOP 2016), which charges one
     unit per statement; here only ticks cost: every rule
     is [wp]'s except [ert(tick(r), X) = r + X], so a tick is the only
     statement that costs time and [ert(S, f)] is the expected total of the
     ticks a run pays plus [f] at its end; a loop is still the least fixpoint
     of its body's transformer.  Requires every [r] to be non-negative and
     the program to have no [observe] (checked by the caller): QFL's values
     lie in [0, oo], and the calculus has no rule for conditioning.  Without
     [ert] a tick costs nothing and this is [wp].

     With [K >= 2] components (and [ert]) every rule but the tick's applies
     [wp]'s rule to each component, and a tick applies [time_elapse]; a loop
     gives one least-fixpoint function per component, all defined over the
     same guard and body.  This is the moment transformer [rt^(K)] of Kura,
     Unno and Tsukada (PLDI 2026, Section 2.3.3, given there for [K = 2]),
     whose least solution is the vector of the moments of the runtime plus
     the post when the program has no nondeterminism (Kura, Urabe and Hasuo,
     TACAS 2019, Theorem C.11).  A nondeterministic choice is refused there:
     resolving it per component gives only a bound on the moments (their
     Example 3.8: 37.5 where the moment is 36), not the moments. *)
  type moments = { qfs : Term.t list; equations : PredSet.t }

  let rec wpt_rep ~share ~ert ~fail ~err ~nd (pgcl : t) (eqs : moments) :
      moments =
    let wpt_rep = wpt_rep ~share ~ert ~fail ~err ~nd in
    let map f = { eqs with qfs = List.map eqs.qfs ~f } in
    (* [shared_continuation] on each component, the names it adds going into
       the one set of equations the components share *)
    let shared_continuation ~share pgcl stmt (eqs : moments) : moments =
      let equations, qfs =
        List.fold_map eqs.qfs ~init:eqs.equations ~f:(fun equations qf ->
            let named = shared_continuation ~share pgcl stmt { qf; equations } in
            (named.equations, named.qf))
      in
      { qfs; equations }
    in
    (* [sampled_continuation] on each component, likewise *)
    let sampled_continuation x (eqs : moments) : moments =
      let equations, qfs =
        List.fold_map eqs.qfs ~init:eqs.equations ~f:(fun equations qf ->
            let named = sampled_continuation ~share pgcl x { qf; equations } in
            (named.equations, named.qf))
      in
      { qfs; equations }
    in
    match pgcl.stmts with
    | SKIP -> eqs
    | IF (cond_fml, t_stmt, f_stmt) ->
        let eqs = shared_continuation ~share pgcl pgcl.stmts eqs in
        let eq_t = wpt_rep { pgcl with stmts = t_stmt } eqs in
        let eq_f = wpt_rep { pgcl with stmts = f_stmt } eqs in
        {
          qfs =
            List.map2_exn eq_t.qfs eq_f.qfs ~f:(fun t f ->
                T_bool.mk_if_then_else (T_bool.of_formula cond_fml) t f);
          equations = PredSet.union eq_t.equations eq_f.equations;
        }
        (* TODO: calculate arguments of predicate *)
    | WHILE (cond_fml, body_stmt) ->
        let params = sort_env_list_of_decls pgcl in
        let new_pred_vars = List.map eqs.qfs ~f:(fun _ -> Ident.mk_fresh_tvar ()) in
        let new_pred_apps =
          List.map new_pred_vars ~f:(fun v ->
              Term.fvar_app_of_senv v params T_real.SReal)
        in
        let eq_body =
          wpt_rep { pgcl with stmts = body_stmt } { eqs with qfs = new_pred_apps }
        in
        let loop_preds =
          List.map3_exn new_pred_vars eq_body.qfs eqs.qfs ~f:(fun v body post ->
              Pred.make Predicate.Mu v params
                (T_bool.mk_if_then_else (T_bool.of_formula cond_fml) body post))
        in
        {
          qfs = new_pred_apps;
          equations =
            List.fold loop_preds ~init:eq_body.equations ~f:(fun acc p ->
                PredSet.add p acc);
        }
    | LOOP (n, body_stmt) ->
        (* [loop(n) { S }] runs [S] exactly [n] times, so its weakest
           preexpectation is [wp(S, ...wp(S, f)...)] with [n] applications;
           the grammar admits only a natural-number literal for [n].  Each
           application builds its own equations: a [while] inside [S] gets a
           fresh function per copy, defined by the same body. *)
        let n =
          match n with
          | Term.FunApp (T_int.Int n, [], _) when Z.(geq n zero) && Z.fits_int n
            ->
              Z.to_int n
          | _ ->
              Common.Refusal.refuse
                "the repetition count %s of a loop statement is not a natural \
                 number"
                (Term.str_of n)
        in
        Fn.apply_n_times ~n (wpt_rep { pgcl with stmts = body_stmt }) eqs
    | ASSIGN (varname, term) ->
        let map' = Map.Poly.of_alist_exn [ (varname, term) ] in
        map (Term.subst map')
    | COMPOUND (stmt1, stmt2) ->
        let f_inter = wpt_rep { pgcl with stmts = stmt2 } eqs in
        wpt_rep { pgcl with stmts = stmt1 } f_inter
    | CHOICE (cond, t_stmt, f_stmt) ->
        let eqs = shared_continuation ~share pgcl pgcl.stmts eqs in
        let eq_t = wpt_rep { pgcl with stmts = t_stmt } eqs in
        let eq_f = wpt_rep { pgcl with stmts = f_stmt } eqs in
        let p, not_p = weights cond in
        {
          qfs =
            List.map2_exn eq_t.qfs eq_f.qfs ~f:(fun t f ->
                guard_weight ~err cond (choice_sum p t not_p f));
          equations = PredSet.union eq_t.equations eq_f.equations;
        }
    | NDCHOICE _ when List.length eqs.qfs > 1 ->
        Common.Refusal.refuse
          "a nondeterministic choice in a moment query is not reduced: \
           resolving it separately in each moment bounds the moments without \
           being them, so neither verdict would be about the moment asked"
    | NDCHOICE (t_stmt, f_stmt) ->
        (* resolved against the bound: [min] for a lower bound ([`Min]) and
           [max] for an upper one ([`Max]), so that in either direction the
           bound holds for every resolution of the choice (every scheduler) *)
        let eqs = shared_continuation ~share pgcl pgcl.stmts eqs in
        let eq_t = wpt_rep { pgcl with stmts = t_stmt } eqs in
        let eq_f = wpt_rep { pgcl with stmts = f_stmt } eqs in
        let name =
          match nd with
          | Some `Min -> "min"
          | Some `Max -> "max"
          | None ->
              Common.Refusal.refuse
                "a nondeterministic choice is resolved only in the \
                 preexpectation of a bound (min for a lower bound, max for an \
                 upper bound), not in the side computations this query needs"
        in
        (* a branch that is itself a choice of the same kind contributes its
           alternatives: [max (max a b) c] is written [max a b c], the form a
           hand-written system has (max is associative), and the one whose
           monotonicity the bound checker recognises *)
        let alternatives = function
          | Term.FunApp (FVar (Ident.Tvar n, _, _), args, _)
            when String.equal n name ->
              args
          | t -> [ t ]
        in
        {
          qfs =
            List.map2_exn eq_t.qfs eq_f.qfs ~f:(fun t f ->
                let args = alternatives t @ alternatives f in
                Term.mk_fvar_app (Ident.Tvar name)
                  (List.map args ~f:(Fn.const T_real.SReal))
                  T_real.SReal args);
          equations = PredSet.union eq_t.equations eq_f.equations;
        }
    | SAMPLE (varname, dist, params) ->
        (* [wp(x := D, f) = E_{v ~ D}[f[x := v]]]: the QFL sampling binder,
           which the bound checker integrates by the distribution's moments;
           a continuation that tests [x] is first named
           ([sampled_continuation]), as for [unif_c] below *)
        let sort =
          List.Assoc.find (sort_env_list_of_decls pgcl) varname
            ~equal:Ident.tvar_equal
        in
        let eqs = sampled_continuation varname eqs in
        { eqs with
          qfs = List.map eqs.qfs ~f:(QFL.Moments.mk ?sort dist params varname);
        }
    | TICK r when ert -> { eqs with qfs = time_elapse r eqs.qfs }
    | TICK _ -> eqs
    | OBSERVE fml ->
        map (fun qf -> T_bool.mk_if_then_else (T_bool.of_formula fml) qf fail)
    (* an event changes no variable, so no expectation sees it *)
    | EVENT _ -> eqs
    (* [x := unif_c(a, b)]: the expectation of the continuation over [x]
       uniform on [a, b], written with the integral binder over [0, 1] at
       [x = a + (b - a) r]; a continuation that resolves a nondeterministic
       choice over an unknown, or applies an unknown and tests [x] in a
       conditional, is first named ([sampled_continuation]), so the choice or
       the conditional is not under the integral.  [r] is taken after the
       naming, apart from the named continuation's arguments too. *)
    | UNIFORM (x, lo, hi) ->
        let eqs = sampled_continuation x eqs in
        let r =
          Ident.mk_fresh_tvar_avoiding ~prefix:"r"
            ~taken:(fun v ->
              List.exists eqs.qfs ~f:(fun qf -> Set.mem (Term.tvs_of qf) v))
            ()
        in
        let at =
          T_real.mk_radd lo
            (T_real.mk_rmul (T_real.mk_rsub hi lo) (Term.mk_var r T_real.SReal))
        in
        {
          eqs with
          qfs =
            List.map eqs.qfs ~f:(fun qf ->
                QFL.Unif.mk r (Term.subst (Map.Poly.singleton x at) qf));
        }
    | CHOOSE _ when List.length eqs.qfs > 1 ->
        Common.Refusal.refuse
          "a real-valued choice in a moment query is not reduced: resolving it \
           separately in each moment bounds the moments without being them"
    | CHOOSE (x, lo, hi, angelic) -> (
        (* [x := demonic(a, b)] is resolved like [{ S1 }[]{ S2 }], against
           the claim: the supremum over [w] in [[a, b]] against an upper bound
           ([`Max]) and the infimum against a lower one ([`Min]);
           [x := angelic(a, b)] the other way.  The supremum is the QFL binder
           [sup w. if a <= w /\ w <= b then F[x := w] else 0], exact because
           every QFL value is at least 0 and an empty interval has supremum
           0; the infimum is [inf w in [a, b]. F[x := w]], which is 0 on an
           empty interval too (the chooser has no move and the run stops), so
           both readings of a program give a blocked state the same value.
           Which pairing of binder and bound a solver reads, and how, is the
           solver's: MuVal reads a supremum against an upper bound as a
           universal choice and the two angelic pairings by a witness, and
           refuses an infimum against a lower bound (the demonic one). *)
        let side =
          match nd with
          | None ->
              Common.Refusal.refuse
                "a real-valued choice is resolved only in the preexpectation \
                 of a bound, not in the side computations this query needs"
          | Some `Max -> if angelic then `Inf else `Sup
          | Some `Min -> if angelic then `Sup else `Inf
        in
        let w =
          Ident.mk_fresh_tvar_avoiding ~prefix:"w"
            ~taken:(fun v ->
              List.exists eqs.qfs ~f:(fun qf -> Set.mem (Term.tvs_of qf) v))
            ()
        in
        let wv = Term.mk_var w T_real.SReal in
        match side with
        | `Inf ->
            map (fun qf ->
                QFL.StochBinders.mk_inf w lo hi
                  (Term.subst (Map.Poly.singleton x wv) qf))
        | `Sup ->
            let inside =
              Formula.and_of [ Formula.leq lo wv; Formula.leq wv hi ]
            in
            map (fun qf ->
                QFL.StochBinders.mk_sup w
                  (T_bool.mk_if_then_else (T_bool.of_formula inside)
                     (Term.subst (Map.Poly.singleton x wv) qf)
                     (T_real.rzero ()))))

  (* the preexpectation of the last component, with every equation *)
  let wpt_vector ~print ~share ~ert ~fail ~err ~nd (pgcl : t) fs =
    let { qfs; equations } =
      wpt_rep ~share ~ert ~fail ~err ~nd pgcl
        { qfs = fs; equations = PredSet.empty }
    in
    EquationSystem.simplify @@ EquationSystem.normalize
    @@ EquationSystem.typeinf ~print pgcl
    @@ { EquationSystem.qf = List.last_exn qfs; equations }

  (* [share] (off by default) lets the reduction name a large continuation
     by an equation of its own ([shared_continuation]); a caller that reads
     [qf] without the equations leaves it off. *)
  let wpt ~print ?(share = false) ?(ert = false) ?f ?(fail = T_real.rzero ())
      ?(err = T_real.rzero ()) ?nd (pgcl : t) =
    let f = Option.value f ~default:(Query.of_term pgcl.query) in
    wpt_vector ~print ~share ~ert ~fail ~err ~nd pgcl [ f ]
  (* if f is nat, translate into real *)

  let wpt_moment ~print ?(share = false) ~posts (pgcl : t) =
    if List.is_empty posts then invalid_arg "wpt_moment: no moment asked";
    wpt_vector ~print ~share ~ert:true ~fail:(T_real.rzero ()) ~err:(T_real.rzero ())
      ~nd:None pgcl posts
end

and Query : sig
  type bound_kind = Upper | Lower

  (** which conditional expectation a bound speaks of, for a program with
      [observe] (Olmedo et al., Conditioning in Probabilistic Programming,
      TOPLAS 40(1), 2018): [Cwp] is [wp(S, f) / wlp(S, 1)], where a diverging
      run counts as one that passed the observations, [Cwlp] its liberal
      [wlp(S, g) / wlp(S, 1)] for [g] bounded by 1, and [R2] is
      [wp(S, f) / wp(S, 1)], normalised over the terminating runs.  Without
      [observe], [Cwp] is [wp(S, f)].  [Ert] is not a conditional
      expectation: it is [ert(S, f)], the expected runtime (the expected sum
      of the ticks) plus [f], defined only for a program without [observe].
      [Moment k], for [k >= 2], is the [k]-th moment [E[(C + f)^k]] of the
      runtime [C] (the sum of the ticks a run pays, over the whole run) plus
      [f] at termination; [Ert] is the case [k = 1], and the grammar reads
      [?Moment[1]] as [Ert].  Same restriction as [Ert]. *)
  type transformer = Cwp | Cwlp | R2 | Ert | Moment of int

  (** [finite]: the query is [?Ex[post] < \infty] or [?Ert[post] < \infty],
      whether the expectation is finite at the initial states; it is then an
      [Upper], [strict] bound whose [value] is the placeholder [0], which no
      obligation reads *)
  type bound = {
    post : Term.t;
    kind : bound_kind;
    value : Term.t;
    strict : bool;
    transformer : transformer;
    finite : bool;
  }

  (** [?Omega["phi"] >= b]: a bound on the probability that the run emits
      infinitely many events and its event word satisfies the LTL formula
      [phi] (Spot's syntax, events as propositions) *)
  type omega = { ltl : string; okind : bound_kind; ovalue : Term.t; ostrict : bool }

  (** [?Dist[p1: c1, ..., pn: cn] spec]: [cells] are the names [pi] with
      their conditions [ci] on a final state, in order (a final state is in
      the cell of the first condition it satisfies, and in none if it
      satisfies none); [spec] is a formula over the names, read as
      probabilities.  The query asks that for every scheduler the
      probabilities of terminating in the cells satisfy [spec]. *)
  type dist = { cells : (Ident.tvar * Formula.t) list; spec : Formula.t }

  type t =
    | Expectation of Term.t
    | Probability of Formula.t
    | Bound of bound
    | Omega of omega
    | Dist of dist

  val mk_expectation : Term.t -> t
  val mk_bound :
    Term.t -> bound_kind -> ?strict:bool -> ?transformer:transformer -> Term.t -> t

  (** [mk_finite post transformer]: [?Ex[post] < \infty] ([Cwp]) or
      [?Ert[post] < \infty] ([Ert]) *)
  val mk_finite : Term.t -> transformer -> t

  (** [transformer_of_string name] reads [cwp], [cwlp] or [r2] *)
  val transformer_of_string : string -> transformer option
  val mk_probability : Formula.t -> t
  val of_term : t -> Term.t
  val bound_of : t -> bound option
  val mk_omega : string -> bound_kind -> ?strict:bool -> Term.t -> t
  val mk_dist : (Ident.tvar * Formula.t) list -> Formula.t -> t

  (** which of the three query forms this is, for a message the user reads *)
  val describe : t -> string
end = struct
  type bound_kind = Upper | Lower
  type transformer = Cwp | Cwlp | R2 | Ert | Moment of int

  (** [finite]: the query is [?Ex[post] < \infty] or [?Ert[post] < \infty],
      whether the expectation is finite at the initial states; it is then an
      [Upper], [strict] bound whose [value] is the placeholder [0], which no
      obligation reads *)
  type bound = {
    post : Term.t;
    kind : bound_kind;
    value : Term.t;
    strict : bool;
    transformer : transformer;
    finite : bool;
  }

  (** [?Omega["phi"] >= b]: a bound on the probability that the run emits
      infinitely many events and its event word satisfies the LTL formula
      [phi] (Spot's syntax, events as propositions) *)
  type omega = { ltl : string; okind : bound_kind; ovalue : Term.t; ostrict : bool }

  (** [?Dist[p1: c1, ..., pn: cn] spec]: [cells] are the names [pi] with
      their conditions [ci] on a final state, in order (a final state is in
      the cell of the first condition it satisfies, and in none if it
      satisfies none); [spec] is a formula over the names, read as
      probabilities.  The query asks that for every scheduler the
      probabilities of terminating in the cells satisfy [spec]. *)
  type dist = { cells : (Ident.tvar * Formula.t) list; spec : Formula.t }

  type t =
    | Expectation of Term.t
    | Probability of Formula.t
    | Bound of bound
    | Omega of omega
    | Dist of dist

  let mk_expectation expr = Expectation expr
  let mk_bound post kind ?(strict = false) ?(transformer = Cwp) value =
    Bound { post; kind; value; strict; transformer; finite = false }

  let mk_finite post transformer =
    Bound
      {
        post;
        kind = Upper;
        value = T_real.rzero ();
        strict = true;
        transformer;
        finite = true;
      }

  let mk_omega ltl okind ?(strict = false) ovalue =
    Omega { ltl; okind; ovalue; ostrict = strict }

  let mk_dist cells spec = Dist { cells; spec }

  let transformer_of_string = function
    | "cwp" -> Some Cwp
    | "cwlp" -> Some Cwlp
    | "r2" -> Some R2
    | _ -> None

  let mk_probability fml = Probability fml

  let of_term = function
    | Expectation expr -> expr
    | Probability fml -> T_bool.of_formula fml
    | Bound { post; _ } -> post
    | Omega _ | Dist _ -> T_real.rone ()

  let bound_of = function Bound bound -> Some bound | _ -> None

  let describe = function
    | Dist { cells; _ } ->
        sprintf "a constraint on the distribution over %d final cells"
          (List.length cells)
    | Omega { ltl; _ } -> sprintf "a bound on the probability of the property %s" ltl
    | Expectation _ -> "the expected value of an expression"
    | Probability _ -> "the probability of a condition"
    | Bound { transformer = Ert; finite = true; _ } ->
        "whether the expected runtime plus an expression is finite"
    | Bound { finite = true; _ } ->
        "whether the expected value of an expression is finite"
    | Bound { transformer = Ert; _ } ->
        "a bound on the expected runtime plus an expression"
    | Bound { transformer = Moment k; _ } ->
        sprintf "a bound on the moment of order %d of the runtime plus an expression" k
    | Bound _ -> "a bound on the expected value of an expression"
end
