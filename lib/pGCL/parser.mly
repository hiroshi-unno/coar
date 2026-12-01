%{
  open Core
  open Ast
  open Ast.LogicOld
  open PgclSyntax

  let mk_bound_query post op bound transformer =
    match op with
    | T_num.NLeq _ -> Query.mk_bound post Query.Upper ~transformer bound
    | T_num.NLt _ -> Query.mk_bound post Query.Upper ~strict:true ~transformer bound
    | T_num.NGeq _ -> Query.mk_bound post Query.Lower ~transformer bound
    | T_num.NGt _ -> Query.mk_bound post Query.Lower ~strict:true ~transformer bound
    | _ -> failwith "unsupported pGCL expectation bound comparator"

  let mk_finite_query post op transformer =
    match op with
    | T_num.NLt _ -> Query.mk_finite post transformer
    | T_num.NLeq _ ->
      Common.Refusal.refuse
        "<= \\infty holds of every expectation; finiteness is asked as < \\infty"
    | _ ->
      Common.Refusal.refuse
        "only < \\infty is a query on infinity (finiteness); >= and > \\infty ask \
         that an expectation be infinite"

  (* [x := demonic(a, b)] and [x := angelic(a, b)]: [x] chosen from the real
     interval [a, b], against the query's claim (as [{ S1 }[]{ S2 }] is) or
     in its favour; the two names are read here rather than lexed as
     keywords, so that neither stops being a variable name *)
  let mk_named_sample varname d params =
    match d, params with
    | ("demonic" | "angelic"), [ lo; hi ] ->
      Statement.mk_choose (Ident.Tvar varname) lo hi
        ~angelic:(String.equal d "angelic")
    | ("demonic" | "angelic"), _ ->
      Common.Refusal.refuse "%s(...) takes the two ends of an interval" d
    | _ ->
    if not (List.mem QFL.Moments.names d ~equal:String.equal) then
      Common.Refusal.refuse "%s(...) is not a distribution (known: %s)" d
        (String.concat ~sep:", " QFL.Moments.names);
    Statement.mk_sample (Ident.Tvar varname) d params
%}

%token BOOL NAT INT REAL CONST
%token RPARAM NPARAM
%token EOF
%token SKIP WHILE
%token IF ELSE
%token TICK OBSERVE LOOP EVENT OMEGA
%token <string> STRING
%token EXPECTATION ERT MOMENT DIST PRQUERY PRINT PLOT OPTIMIZE
%token DUNIFORM CUNIFORM GEOMETRIC POISSON NORMAL
%token LOGDIST BINOMIAL BERNOULLI IID
%token TRUE FALSE INFINITY
%token ASSIGN
%token LPAREN RPAREN
%token LBRACKET RBRACKET
%token LBRACE RBRACE
%token COMMA
%token AND OR
%token <Ast.LogicOld.pred_sym> PREDSYM
%token EQUAL
%token COLON
%token PLUS MINUS MULT DIV MOD
%token POW NOT
%token <int> NATL
%token <string> REALL
%token <string> ID

%start toplevel
%type <Program.t> toplevel
%start expr
%type <Term.t> expr
%%

toplevel:
    decls=Declarations insts=Instructions query=Query others=Queries EOF 
		{ decls |> ( fun (vars,consts,nat_vars) -> Program.make ~nat_vars ~others (vars,consts) insts query ) }
    | decls=Declarations insts=Instructions EOF 
		{ 
			let termination = 
			  Query.mk_expectation (T_real.rone ())
			in
			decls |> ( fun (vars,consts,nat_vars) -> Program.make ~nat_vars (vars,consts) insts termination ) 
			}

expr:
	expr=Expr EOF { expr }

Declarations:
	var=VarDeclaration decls=Declarations {
    decls |> fun (vars, consts, nat_vars) ->
      let (decl, nat_var) = var in
      (decl :: vars, consts, Option.to_list nat_var @ nat_vars)
  }
	| const=ConstantDeclaration decls=Declarations { decls |> fun (vars, consts, nat_vars) -> (vars, const :: consts, nat_vars) }
	| { ([], [], []) }


/* A [nat] variable is an integer (sort Int) that is non-negative: the sort is
   kept here, and the non-negativity is recorded in [nat_vars] and becomes a
   constraint on the domain of the reduction's equations.  An [int] variable
   is an ordinary integer of either sign: subtraction on it is ordinary, and
   it is in no [nat_vars], so neither monus nor the domain constraint
   applies. */
VarDeclaration:
	BOOL varname=ID { ((Ident.Tvar varname, T_bool.SBool), None) }
  | NAT varname=ID  { ((Ident.Tvar varname, T_int.SInt), Some (Ident.Tvar varname)) }
  | INT varname=ID  { ((Ident.Tvar varname, T_int.SInt), None) }
  | REAL varname=ID { ((Ident.Tvar varname, T_real.SReal), None) }
  | RPARAM varname=ID { ((Ident.Tvar varname, T_real.SReal), None) }
  | NPARAM varname=ID { ((Ident.Tvar varname, T_int.SInt), None) }

ConstantDeclaration:
| CONST varname=ID ASSIGN body=Expr { (Ident.Tvar varname, Term.sort_of body, body) }

Instructions:
	inst=Instruction insts=Instructions { Statement.mk_compound inst insts }
  | inst=Instruction { inst }

Queries:
    query=Query queries=Queries { query :: queries }
	| { [] }

Instruction:
	SKIP { Statement.mk_skip () }
  | WHILE LPAREN cond=T_bool RPAREN body=Block {
	  Statement.mk_while (Formula.of_bool_term cond) body
	}
  | IF LPAREN cond=T_bool RPAREN then_blk=Block else_blk=Block {
	  Statement.mk_if (Formula.of_bool_term cond) then_blk else_blk
	}
  | IF LPAREN cond=T_bool RPAREN then_blk=Block ELSE else_blk=Block {
	  Statement.mk_if (Formula.of_bool_term cond) then_blk else_blk
	}
  | varname=ID ASSIGN rvalue=Rvalue {
	  Statement.mk_assign (Ident.Tvar varname) rvalue
	}
  /* [x := D(params)]: [x] drawn from a distribution of the QFL sampling
     binder (geometric, poisson, normal) */
  | varname=ID ASSIGN GEOMETRIC LPAREN p=Expr RPAREN {
	  Statement.mk_sample (Ident.Tvar varname) "geometric" [ p ]
	}
  | varname=ID ASSIGN POISSON LPAREN l=Expr RPAREN {
	  Statement.mk_sample (Ident.Tvar varname) "poisson" [ l ]
	}
  | varname=ID ASSIGN NORMAL LPAREN m=Expr COMMA sd=Expr RPAREN {
	  Statement.mk_sample (Ident.Tvar varname) "normal" [ m; sd ]
	}
  /* [x := D(params)] for the other distributions of the QFL sampling binder
     ([normal_var], [exponential], [beta], [chi_squared], [laplace],
     [rayleigh]), named by an identifier so that none of these names becomes a
     keyword and stops being a variable name; an identifier that names no
     distribution is refused here, with the list of those that do */
  | varname=ID ASSIGN d=ID LPAREN p=Expr RPAREN { mk_named_sample varname d [ p ] }
  | varname=ID ASSIGN d=ID LPAREN p1=Expr COMMA p2=Expr RPAREN {
	  mk_named_sample varname d [ p1; p2 ]
	}
  /* [{ S1 }[]{ S2 }]: a nondeterministic choice */
  | lblk=Block LBRACKET RBRACKET rblk=Block {
	  Statement.mk_ndchoice lblk rblk
	}
  | lblk=Block LBRACKET cond=Expr RBRACKET rblk=Block {
	  Statement.mk_choice cond lblk rblk
	}
  | TICK LPAREN expr=Expr RPAREN { Statement.mk_tick expr }
  | OBSERVE LPAREN fml=T_bool RPAREN { Statement.mk_observe (Formula.of_bool_term fml) }
  /* [event(a)]: emits the letter [a] of an [?Omega] query's alphabet */
  | EVENT LPAREN a=ID RPAREN { Statement.mk_event a }
  /* [x := unif_c(a, b)]: [x] drawn uniformly from the real interval [a, b] */
  | varname=ID ASSIGN CUNIFORM LPAREN lo=Expr COMMA hi=Expr RPAREN {
	  Statement.mk_uniform (Ident.Tvar varname) lo hi
	}
  | LOOP LPAREN n_loop=NATL RPAREN body=Block ;{ Statement.mk_loop (T_int.from_int n_loop) body }

Query:
	EXPECTATION LBRACKET expr=Expr RBRACKET { Query.mk_expectation expr }
  /* [?Omega["phi"] >= b]: a bound on the probability that the run emits
     infinitely many events and its event word satisfies the LTL formula phi */
  | OMEGA LBRACKET ltl=STRING RBRACKET op=PREDSYM bound=Expr {
      match op with
      | T_num.NLeq _ -> Query.mk_omega ltl Query.Upper bound
      | T_num.NLt _ -> Query.mk_omega ltl Query.Upper ~strict:true bound
      | T_num.NGeq _ -> Query.mk_omega ltl Query.Lower bound
      | T_num.NGt _ -> Query.mk_omega ltl Query.Lower ~strict:true bound
      | _ -> failwith "unsupported comparator in an ?Omega query"
    }
  | EXPECTATION LBRACKET post=Expr RBRACKET op=PREDSYM bound=Expr {
      mk_bound_query post op bound Query.Cwp
    }
  /* The conditional expectation transformer a bound speaks of on a program
     with observe, written as a word after the bound: cwp (the default), cwlp
     or r2.  A bare word adds no conflict: an identifier already follows an
     expression wherever an instruction comes next, which a bracketed
     [cwp] would not. */
  | EXPECTATION LBRACKET post=Expr RBRACKET op=PREDSYM bound=Expr name=ID {
      match Query.transformer_of_string name with
      | Some transformer -> mk_bound_query post op bound transformer
      | None ->
        Common.Refusal.refuse
          "unknown expectation transformer %s: expected cwp, cwlp or r2" name
    }
  /* A bound on the expected runtime, the sum of the ticks a run pays, plus
     the post-expectation: ert(S, post), the tick-cost variant of Kaminski
     et al.'s calculus (ESOP 2016, where every statement costs a unit).  It
     takes no transformer word: the conditional transformers are about
     observe, which the runtime calculus does not have. */
  | ERT LBRACKET post=Expr RBRACKET op=PREDSYM bound=Expr {
      mk_bound_query post op bound Query.Ert
    }
  /* [?Moment[k][f] <= b]: a bound on the k-th moment E[(C + f)^k] of the
     runtime C (the sum of the ticks a run pays) plus the post-expectation f
     at termination, for a literal k >= 1; k = 1 is [?Ert[f]].  The order is
     a literal because the reduction builds one equation per loop and
     moment.  A keyword of its own rather than [?Ert[k][f]], where
     [?Ert[2]] would begin both a moment query and an expected-runtime
     query with post 2, or [?Ert^k], which reads as the k-th power of the
     expected runtime, a different number. */
  | MOMENT LBRACKET k=NATL RBRACKET LBRACKET post=Expr RBRACKET op=PREDSYM bound=Expr {
      if k < 1 then
        Common.Refusal.refuse
          "the order %d of a ?Moment query must be at least 1 (the 0-th \
           moment of the runtime is 1)" k;
      mk_bound_query post op bound (if k = 1 then Query.Ert else Query.Moment k)
    }
  /* [?Dist[p1: c1, ..., pn: cn] phi]: for every resolution of the
     nondeterminism, the probabilities p1, ..., pn that the run terminates in
     a state of the cells c1, ..., cn satisfy phi; the cell of a final state
     is the first ci it satisfies (Watanabe and Unno, IJCAI 2026) */
  | DIST LBRACKET cells=separated_nonempty_list(COMMA, Cell) RBRACKET spec=T_bool {
      Query.mk_dist cells (Formula.of_bool_term spec)
    }
  /* [?Ex[post] < \infty] and [?Ert[post] < \infty]: whether the
     expectation (the expected runtime plus [post]) is finite at the initial
     states, e.g. positive almost-sure termination as [?Ert[0] < \infty].
     [<= \infty] holds of every expectation and [>= \infty] asks
     infiniteness, which is not a query; both are refused. */
  | EXPECTATION LBRACKET post=Expr RBRACKET op=PREDSYM INFINITY {
      mk_finite_query post op Query.Cwp
    }
  | ERT LBRACKET post=Expr RBRACKET op=PREDSYM INFINITY {
      mk_finite_query post op Query.Ert
    }
 /*
 | PRQUERY LBRACKET expr=Expr RBRACKET { Program.prquery_of expr }
 | PRINT { Program.print_query () }
 | PLOT LBRACKET pb=PlotBlock RBRACKET { Program.plot_query_of pb }
 | OPTIMIZE LBRACKET opb=OptimizeBlock RBRACKET { Program.optimize_query_of opb }
 */

/*PlotBlock:
	v1=ID { Program.PlotVar (Ident.Tvar v1) }
  | v1=ID COMMA v2=ID { Program.PlotVarPair (Ident.Tvar v1, Ident.Tvar v2) }
  | v1=ID COMMA v2=ID COMMA lit=Literal {
	  let bound =
		match lit with
		| Program.LitInt n -> Term.mk_int n
		| Program.LitReal r -> T_real.mk_real (Q.of_string r)
	  in
	  Program.PlotVarBound (Ident.Tvar v1, Ident.Tvar v2, bound)
	}*/

Cell:
	name=ID COLON cond=T_bool { (Ident.Tvar name, Formula.of_bool_term cond) }

Block:
	LBRACE insts=Instructions RBRACE { insts }
	| LBRACE  RBRACE { Statement.mk_skip () }

Rvalue:
	expr=Expr { expr }
/*Rvalue:
	DUNIFORM LPAREN low=Expr COMMA high=Expr RPAREN {
	  Statement.mk_duniform low high
	}
  | CUNIFORM LPAREN low=Expr COMMA high=Expr RPAREN {
	  Statement.mk_cuniform low high
	}
  | GEOMETRIC LPAREN expr=Expr RPAREN {
	  Statement.mk_geometric expr
	}
  | POISSON LPAREN expr=Expr RPAREN {
	  Statement.mk_poisson expr
	}
  | LOGDIST LPAREN expr=Expr RPAREN {
	  Statement.mk_logdist expr
	}
  | BINOMIAL LPAREN n=Expr COMMA p=Expr RPAREN {
	  Statement.mk_binomial n p
	}
  | BERNOULLI LPAREN expr=Expr RPAREN {
	  Statement.mk_bernoulli expr
	}
  | IID LPAREN rv=Rvalue COMMA varname=ID RPAREN {
	  Statement.mk_iid rv (Ident.Tvar varname)
	}
  | expr=T_Num { Statement.mk_expr expr }*/

Expr:
	T_bool { $1 }
	| T_Num { $1 }

T_bool:
    T_boolOr { $1 }

T_boolOr:
	e1=T_boolOr OR e2=T_boolAnd
		{ T_bool.of_formula @@ Formula.mk_or (Formula.of_bool_term e1) (Formula.of_bool_term e2) }
	| T_boolAnd { $1 }

T_boolAnd:
	e1=T_boolAnd AND e2=T_boolNeg
		{ T_bool.of_formula @@ Formula.mk_and (Formula.of_bool_term e1) (Formula.of_bool_term e2) }
	| T_boolNeg { $1 }

T_boolNeg:
  NOT e=T_boolNeg
  		{ T_bool.negate e}
  | T_boolAtom { $1 }

T_boolAtom:
  | atom=Atom { T_bool.of_atom atom }
  | varname=ID { Term.mk_var (Ident.Tvar varname) @@ Sort.mk_fresh_svar () }
  | LPAREN T_bool RPAREN { $2 }


Atom:
  |	TRUE { Atom.mk_true ~info:Dummy () }
  |	FALSE { Atom.mk_false ~info:Dummy () }
  | e1=T_Num op=PREDSYM e2=T_Num { Atom.mk_app (Predicate.mk_psym op) [e1; e2] }
//   | e1=Expr EQUAL e2=Expr {
// 	Atom.mk_app (Predicate.mk_psym T_bool.Eq) [e1;e2]
//   }
  | e1=T_Num EQUAL e2=T_Num {
	Atom.mk_app (Predicate.mk_psym T_bool.Eq) [e1;e2]
  }

T_Num:
	T_NumAddSub { $1 }

T_NumAddSub:
  e1=T_NumAddSub PLUS e2=T_NumMulDivMod { T_num.mk_nadd e1 e2 }
	| e1=T_NumAddSub MINUS e2=T_NumMulDivMod { T_num.mk_nsub e1 e2 }
	| T_NumMulDivMod { $1 }

 /*Expr4:
  e4=Expr4 COLON e5=Expr5 { Expr.mk_mul e4 e5 }
	| Expr5 { $1 }*/

/* The arithmetic operators are sort-polymorphic and are resolved by
   [PGCL.Util.elaborate]: [%] on two integer operands is the remainder
   rounding toward zero; [/] between two integer operands is integer
   division rounding toward zero inside the program (an assignment's value,
   a guard, an observed condition), and exact division in an expectation, a
   bound, a choice weight or a probability; [-] between [nat] operands is
   truncated subtraction, and ordinary on [int] ones.
   Toward zero (truncation) is a choice made for operands of either sign; it
   agrees with flooring and with SMT-LIB's Euclidean division whenever the
   dividend is non-negative and the divisor positive, which is every division
   over [nat] values with a positive divisor. */
T_NumMulDivMod:
  e1=T_NumMulDivMod MULT e2=T_NumPow { T_num.mk_nmul e1 e2 }
	| e1=T_NumMulDivMod DIV e2=T_NumPow { T_num.mk_ndiv Value.Truncated e1 e2 }
	| e1=T_NumMulDivMod MOD e2=T_NumPow { T_num.mk_nrem Value.Truncated e1 e2 }
	| T_NumPow { $1 }

T_NumPow:
  e1=T_NumAtom POW e2=T_NumPow { T_num.mk_npower e1 e2 }
	| T_NumAtom { $1 }

/* TODO: Implement infinity */
T_NumAtom:
	LPAREN e=T_Num RPAREN { e }
  /* [(e1, ..., en)], n >= 2: a vector; a file with vectors denotes one
     program and query per index (see [Util.expand_vectors]) */
  | LPAREN e=Expr COMMA es=separated_nonempty_list(COMMA, Expr) RPAREN
  	{ T_tuple.mk_tuple_cons (List.map (e :: es) ~f:Term.sort_of) (e :: es) }
  | LBRACKET e=T_bool RBRACKET
  	{ T_bool.mk_if_then_else e (T_real.rone ()) (T_real.rzero ())  }
  | varname=ID { Term.mk_var (Ident.Tvar varname) @@ Sort.mk_fresh_svar () }
  /* a numeral takes the sort its context requires: an integer beside a [nat]
     variable, a real in a probability weight such as [1/2] or an expectation */
  | n=NATL { T_num.mk_value (string_of_int n) }
  | r=REALL { T_real.mk_real (Q.of_string r) }

/*   | INFINITY { AstPgcl.Infinity } */
