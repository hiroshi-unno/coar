%{
  open Core
  open Ast
  open Ast.LogicOld

(* [query_of ~exists:(eparams, econstr) params left right]: the bound query
   [exists eparams. econstr /\ forall params. left => right], [right] an atom
   comparing a function application with a bound *)
let query_of ~exists:(eparams, econstr) params left right =
  if Formula.is_atom right then
    let atm, _ = Formula.let_atom right in
    if Atom.is_psym_app atm then
      let op, args, _ = Atom.let_psym_app atm in
      let left =
      match left with
      | None -> None
      | Some fml ->
        Option.return @@
          Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some T_real.SReal)
            ~senv:(Map.Poly.of_alist_exn (params @ eparams)) fml
      in
      let econstr =
        Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some T_real.SReal)
          ~senv:(Map.Poly.of_alist_exn eparams) econstr
      in
      (* [head op bound] with the function application on the left; [kind] and
         [strict] say which side of the bound the function is on.  A query
         written with the bound on the left, [b <= F x], is the same bound
         read from the other side, [F x >= b]: a lower bound.  When both
         sides could be a head ([y <= F] for a parameter [y]), the left one is
         taken here and [Util] swaps the two if only the right one names a
         function of the problem. *)
      let head = function
        | Term.Var (name, _, _) -> Some (name, [])
        | FunApp (FVar (name, _, _), args, _) -> Some (name, args)
        | _ -> None
      in
      let check kind strict (name, args) bound =
        Problem.Check
          { eparams; econstr; params; left; kind; name; args; bound; strict }
      in
      let mirror = function Problem.UB -> Problem.LB | Problem.LB -> Problem.UB in
      let kind, strict =
        match op with
        | T_num.NLeq _ -> (Problem.UB, false)
        | T_num.NLt _ -> (Problem.UB, true)
        | T_num.NGeq _ -> (Problem.LB, false)
        | T_num.NGt _ -> (Problem.LB, true)
        | _ ->
          Common.Refusal.refuse "the query %s is not a bound (<=, <, >=, >)"
            (Atom.str_of atm)
      in
      (* [F args < oo]: the finiteness query.  [oo] is read as infinity only
         as a whole side of the query's comparison, and only when the query
         does not bind a variable of that name; [F args <= oo] holds of every
         QFL value and a lower bound [oo] asks infiniteness, which is not a
         query, so both are refused rather than read as a bound by a free
         variable *)
      let is_oo = function
        | Term.Var (Ident.Tvar "oo", _, _) ->
          not (List.exists params ~f:(fun (x, _) ->
                   String.equal (Ident.name_of_tvar x) "oo"))
        | _ -> false
      in
      let finite kind strict (name, args) =
        match kind, strict with
        | Problem.UB, true -> Problem.Finite { params; left; name; args }
        | Problem.UB, false ->
          Common.Refusal.refuse
            "the query %s holds of every QFL value; finiteness is asked as < oo"
            (Atom.str_of atm)
        | Problem.LB, _ ->
          Common.Refusal.refuse
            "the query %s asks that a value be infinite, which is not a query"
            (Atom.str_of atm)
      in
      let no_head () =
        Common.Refusal.refuse "the query %s bounds no function on either side"
          (Atom.str_of atm)
      in
      match args with
        | [lhs; rhs] when is_oo rhs -> (
          match head lhs with Some h -> finite kind strict h | None -> no_head ())
        | [lhs; rhs] when is_oo lhs -> (
          match head rhs with
          | Some h -> finite (mirror kind) strict h
          | None -> no_head ())
        | [lhs; rhs] -> (
          match head lhs, head rhs with
          | Some h, _ -> check kind strict h rhs
          | None, Some h -> check (mirror kind) strict h lhs
          | None, None -> no_head ())
        | _ ->
          Common.Refusal.refuse "the query %s is not a bound (<=, <, >=, >)"
            (Atom.str_of atm)
    else
      Common.Refusal.refuse "the query %s is not a bound (<=, <, >=, >)"
        (Formula.str_of right)
  else
    Common.Refusal.refuse "the query %s is not a bound (<=, <, >=, >)"
      (Formula.str_of right)

(* [query_of_formula exists fml]: the bound query a formula states.  Its
   shapes: an atom [F e R b]; [forall xs. F e R b] and [forall xs. pre =>
   F e R b], the variables [xs] universal; and either of those under
   [exists ps.], the parameters [ps] existential (chosen by the solver).  The
   constraint of existential parameters is written [exists ps s.t. phi.]
   (the [Query] rule) and arrives in [exists]. *)
let rec query_of_formula ((eparams, econstr) as exists) fml =
  if Formula.is_atom fml then query_of ~exists [] None fml
  else if Formula.is_bind fml then
    let binder, bounds, body, _ = Formula.let_bind fml in
    match binder with
    | Formula.Forall ->
        if Formula.is_imply body then
          let left, right, _ = Formula.let_imply body in
          query_of ~exists bounds (Some left) right
        else query_of ~exists bounds None body
    | Formula.Exists when List.is_empty eparams && Formula.is_true econstr ->
        query_of_formula (bounds, econstr) body
    | _ ->
        Common.Refusal.refuse
          "the query %s is not [exists ps [s.t. phi]. forall xs. pre => F e R b] \
           (one existential block, then one universal block)"
          (Formula.str_of fml)
  else
    Common.Refusal.refuse
      "the query %s is not a bound of a function application (<=, <, >=, >)"
      (Formula.str_of fml)
%}

%token INT BOOL REAL
%token LPAREN RPAREN LBRACKET RBRACKET EOF
%token <Ast.LogicOld.Predicate.fixpoint> EQFIX
%token <Ast.LogicOld.Formula.binder> BINDER
%token COLON SEMI PERIOD COMMA BAR ARROW
%token NOT
%token AND OR IMPLY IFF
%token MINUS ADD MULT DIV MOD MAX MIN UNIF SUP INF RND IN TILDE DRAW
%token <Ast.LogicOld.pred_sym> PREDSYM
%token <int> INTL
%token <string> REALL
%token TRUE FALSE
%token WHERE REQUIRES CERTIFICATE
%token <string> ID
%token DIST ENSURES
%token IF THEN ELSE

%start toplevel
%type <Problem.t list> toplevel
%start query
%type <Problem.query> query
%%

/* [Q1; ...; Qn s.t. F1; ...; Fm]: several queries of one system of
   equations, one problem each, in the order written */
toplevel:
    queries=separated_nonempty_list(SEMI, Query) WHERE preds=Funs EOF {
      List.map queries ~f:(Problem.make preds) }

query:
    query=Query EOF { query }

Query:
    fml=Formula { query_of_formula ([], Formula.mk_true ()) fml }
  /* [exists (p1 : s1) ... (pn : sn) s.t. phi. Q]: the parameters [p1 ... pn]
     are chosen by the solver (parameter synthesis: there are values of them
     satisfying [phi] for which the bound query [Q] holds); [exists ps. Q],
     without a constraint, is a [Formula] read by [query_of_formula].  An
     integer literal right before the closing [.] is lexed with it as a real
     literal ([a <= 10.] is [a <= 10.0] with no [.]): write a space. */
  | binder=BINDER bounds=Bounds WHERE constr=Formula PERIOD fml=Formula {
      match binder with
      | Formula.Exists -> query_of_formula (bounds, constr) fml
      | _ ->
        Common.Refusal.refuse
          "[s.t.] constrains existential parameters only: write [forall xs. pre => ...] for a precondition"
    }
  | DIST LPAREN name=ID args=FvarAppArgs RPAREN ENSURES params=Bounds ARROW LPAREN bound=Formula RPAREN {
      DistCheck { name = Ident.Tvar name; args; params; bound }
    }

Funs:
    f=Fun SEMI preds=Funs { f :: preds }
  | f=Fun SEMI { [f] }

/* [| annots]: hints for the templates; [certificate e]: a lower-bound
   certificate for the function, a term over its arguments that the
   almost-sure procedure checks instead of synthesising one; [requires
   constrs]: the domain of the function, the states at which its equation is
   read (an antecedent of every obligation the bound checker states on it) */
Fun:
    funname=ID bounds=Bounds COLON REAL annots=Annots cert=Cert constrs=Requires fix=EQFIX body=T_num {
      Pred.make fix (Ident.Tvar funname) bounds body ~annots ?cert ~arg_constrs:constrs
    }

Cert:
    { None }
  | CERTIFICATE t=T_num { Some t }

Annots:
    { [] }
  | BAR fmls=Formulas { fmls }

Requires:
    { [] }
  | REQUIRES fmls=Formulas { fmls }

Formulas:
    fml=Formula { [fml] }
  | fml=Formula COMMA fmls=Formulas { fml :: fmls }

/* Ast.LogicOld.Formula.t */
/* not including LetRec */
Formula:
    fml=FormulaBinder { fml }

FormulaBinder:
    binder=BINDER bounds=Bounds PERIOD body=Formula { Formula.mk_bind binder bounds body }
  | fml=FormulaIff { fml }

FormulaIff:
    left=FormulaImply IFF right=FormulaImply { Formula.mk_iff left right }
  | fml=FormulaImply { fml }

FormulaImply:
    left=FormulaOr IMPLY right=FormulaImply { Formula.mk_imply left right }
  | fml=FormulaOr { fml }

FormulaOr:
    left=FormulaAnd OR right=FormulaOr { Formula.mk_or left right }
  | fml=FormulaAnd { fml }

FormulaAnd:
    left=FormulaNeg AND right=FormulaAnd { Formula.mk_and left right }
  | fml=FormulaNeg { fml }

FormulaNeg:
    NOT fml=FormulaNegParen { Formula.mk_neg fml }
  | fml=FormulaAtom { fml }

FormulaNegParen:
    NOT fml=FormulaNegParen { Formula.mk_neg fml }
  | LPAREN fml=Formula RPAREN { fml }

FormulaAtom:
    atom=Atom { Formula.mk_atom atom }
  | LPAREN fml=Formula RPAREN { fml }


/* Ast.LogicOld.Atom.t */
Atom:
    atom=T_bool { atom }
  | TRUE { Atom.mk_true ~info:Dummy () }
  | FALSE { Atom.mk_false ~info:Dummy () }

/*AtomAppArgs:
    { [] }
  | arg=T_numAtom args=AtomAppArgs { arg :: args }*/


/* Ast.LogicOld.Term.t */
/* Ast.LogicOld.T_num */
/* Term:
    t=T_num { t } */

T_num:
    t=T_numAddSub { t }
  | IF cond=Formula THEN t1=T_num ELSE t2=T_num {
      T_bool.mk_if_then_else (T_bool.of_formula cond) t1 t2
    }
  /* [unif r. F]: the integral of [F] over [r] in [0, 1]; like [if], the body
     extends as far to the right as possible, so [unif r. F + G] integrates
     [F + G] and a smaller scope is written in parentheses */
  | UNIF x=ID PERIOD t=T_num { Unif.mk (Ident.Tvar x) t }
  /* [draw z ~ geometric(p). F], [draw z ~ poisson(l). F], [draw z ~ normal(m, s). F]:
     the expectation of [F] for [z] drawn from the distribution; scopes like [unif] */
  | DRAW x=ID TILDE d=ID LPAREN ps=separated_nonempty_list(COMMA, T_num) RPAREN PERIOD t=T_num {
      Moments.mk d ps (Ident.Tvar x) t }
  /* [draw z : int ~ geometric(p). F]: the sample is an integer (the
     geometric and the Poisson take natural values); without a sort it is a
     real */
  | DRAW x=ID COLON s=Sort TILDE d=ID LPAREN ps=separated_nonempty_list(COMMA, T_num) RPAREN PERIOD t=T_num {
      Moments.mk ~sort:s d ps (Ident.Tvar x) t }
  /* [sup z. F] and [rnd z in [a, b] ~ p. F] scope like [unif]: the body
     extends as far to the right as possible.  The density [p] is a single
     atom (a number, a variable or a parenthesised term), so that the period
     after it is unambiguous. */
  | SUP x=ID PERIOD t=T_num { StochBinders.mk_sup (Ident.Tvar x) t }
  /* [inf z in [a, b]. F]: scopes like [sup]; worth 0 when [a > b] */
  | INF x=ID IN LBRACKET lo=T_num COMMA hi=T_num RBRACKET PERIOD t=T_num {
      StochBinders.mk_inf (Ident.Tvar x) lo hi t }
  | RND x=ID IN LBRACKET lo=T_num COMMA hi=T_num RBRACKET PERIOD t=T_num {
      StochBinders.mk_rnd (Ident.Tvar x) lo hi t }
  | RND x=ID IN LBRACKET lo=T_num COMMA hi=T_num RBRACKET TILDE d=T_numAtom PERIOD t=T_num {
      StochBinders.mk_rnd ~density:d (Ident.Tvar x) lo hi t }

T_numAddSub:
    t=T_numMulDivMod { t }
  | t1=T_numAddSub ADD t2=T_numMulDivMod { T_num.mk_nadd t1 t2 }
  | t1=T_numAddSub MINUS t2=T_numMulDivMod { T_num.mk_nsub t1 t2 }

T_numMulDivMod:
    t=T_numNeg { t }
  | t1=T_numMulDivMod MULT t2=T_numNeg { T_num.mk_nmul t1 t2 }
  | t1=T_numMulDivMod DIV t2=T_numNeg { T_num.mk_ndiv Value.Truncated t1 t2 }
  | t1=T_numMulDivMod MOD t2=T_numNeg { T_num.mk_nrem Value.Truncated t1 t2 }

T_numNeg:
    t=T_numAtom { t }
  | MINUS t=T_numNeg { T_num.mk_nneg t }
  | MAX args=FvarAppArgs {
    Term.mk_fvar_app (Ident.Tvar "max") (List.map args ~f:(fun _ -> T_real.SReal)) T_real.SReal args }
  | MIN args=FvarAppArgs {
    Term.mk_fvar_app (Ident.Tvar "min") (List.map args ~f:(fun _ -> T_real.SReal)) T_real.SReal args }
  /* [real(t)]: the integer [t] as a real, the only conversion; there is no
     implicit one */
  | REAL LPAREN t=T_num RPAREN { T_irb.mk_int_to_real t }
  | funname=ID args=FvarAppArgs1 {
      Term.mk_fvar_app (Ident.Tvar funname)
        (List.map args ~f:(fun t -> if T_tuple.is_stuple t then T_real.SReal else Term.sort_of t))
        T_real.SReal args
    }

T_numAtom:
    LPAREN t=T_num RPAREN { t }
  | LBRACKET ts=T_nums RBRACKET { T_tuple.mk_tuple_cons (List.map ts ~f:Term.sort_of) ts }
  | n=INTL { T_int.from_int n }
  | n=REALL { T_real.mk_real (Q.of_string n) }
  | varname=ID { Term.mk_var (Ident.Tvar varname) @@ Sort.mk_fresh_svar () }

FvarAppArgs:
    { [] }
  | arg=T_numAtom args=FvarAppArgs { arg :: args }

/* Arguments of a function/predicate application: at least one. A bare `ID` at
   the head of a term is a variable (T_numAtom), not a nullary application --
   do not allow the empty list here. Allowing it makes every bare `ID`
   ambiguous between the two, which LR(1) cannot resolve.
   Nullary predicates still work: they parse as variables and are substituted
   by name from the solution map, so `.qhes` files need no `P ()` form. */
FvarAppArgs1:
    arg=T_numAtom args=FvarAppArgs { arg :: args }

/* Ast.LogicOld.T_bool */
T_bool:
    t1=T_num op=PREDSYM t2=T_num { Atom.mk_app (Predicate.mk_psym op) [t1; t2] }

/* Ast.LogicOld.Predicate.t */
/* not including Fixpoint */
/* Predicate.Psym is dealt with by T_bool */
/* Predicate:
    varname=ID { Predicate.mk_var (Ident.Tvar varname) [] } */


/* Ast.LogicOld.Sort.t */
Sort:
    INT { T_int.SInt }
  | BOOL { T_bool.SBool }
  | REAL { T_real.SReal }

/* Bounds */
Bounds:
    { [] }
  | LPAREN varname=ID COLON sort=Sort RPAREN bounds=Bounds {
    (Ident.Tvar varname, sort) :: bounds
  }

/* T_nums */
T_nums:
    t = T_num { [t] }
  | t = T_num SEMI ts = T_nums { t :: ts }
