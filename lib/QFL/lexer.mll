{
  open Core
  open Ast.LogicOld

  exception SyntaxError of string
}

rule main = parse
  (* ignore spacing and newline characters *)
  [' ' '\t' '\r']+ { main lexbuf }
| '\n'
| "//"[^'\n']*?'\n' { Lexing.new_line lexbuf; main lexbuf }
| "/*" { comment (Lexing.lexeme_start_p lexbuf) lexbuf; main lexbuf }

| "dist" { Parser.DIST }
| "ensures" { Parser.ENSURES }
| "if" { Parser.IF }
| "then" { Parser.THEN }
| "else" { Parser.ELSE }
| "true" { Parser.TRUE }
| "false" { Parser.FALSE }
| "int" { Parser.INT }
| "bool" { Parser.BOOL }
| "real" { Parser.REAL }
| "=mu" { Parser.EQFIX Predicate.Mu }
| "=nu" { Parser.EQFIX Predicate.Nu }
| "/\\" { Parser.AND }
| "\\/" { Parser.OR }
| "!" | "not" { Parser.NOT }
| "and" { Parser.AND }
| "or" { Parser.OR }
| "->" { Parser.ARROW }
| "=>" { Parser.IMPLY }
| "<=>" { Parser.IFF }
| "-" { Parser.MINUS }
| "+" { Parser.ADD }
| "*" { Parser.MULT }
(* This format's [/] and [%] are the truncated pair.  [tdiv] and [rem] are
   the spellings the shared term printer writes for that pair, accepted so
   that a printed problem reads back as the same one. *)
| "/" | "div" | "tdiv" { Parser.DIV }
| "%" | "rem" { Parser.MOD }
| "mod" { Parser.MOD }
| "max" { Parser.MAX}
(* [unif r. F]: the integral of [F] over [r] in [0, 1] *)
| "unif" { Parser.UNIF }
(* [draw z ~ geometric(p). F] and its Poisson and normal forms *)
| "draw" { Parser.DRAW }
(* [sup z. F]: the supremum of [F] over all reals [z];
   [rnd z in [a, b] ~ p. F]: the expectation of [F] for [z] drawn from the
   density [p] on [a, b] (uniform when [~ p] is absent) *)
| "sup" { Parser.SUP }
(* [inf z in [a, b]. F]: the infimum of [F] over [z] in [a, b] ([0] when
   [a > b]) *)
| "inf" { Parser.INF }
| "rnd" { Parser.RND }
| "in" { Parser.IN }
| "~" { Parser.TILDE }
| "min" { Parser.MIN }
(* [F (x : int) : real requires x >= 0 =mu ...]: the domain of an equation *)
| "requires" { Parser.REQUIRES }
(* [F (x : real) : real certificate e =nu ...]: a lower-bound certificate the
   input supplies for the equation, checked by the almost-sure procedure *)
| "certificate" { Parser.CERTIFICATE }
| ">=" { Parser.PREDSYM (T_num.NGeq (Ast.Ident.mk_fresh_svar ())) }
| ">" { Parser.PREDSYM (T_num.NGt (Ast.Ident.mk_fresh_svar ())) }
| "<=" { Parser.PREDSYM (T_num.NLeq (Ast.Ident.mk_fresh_svar ())) }
| "<" { Parser.PREDSYM (T_num.NLt (Ast.Ident.mk_fresh_svar ())) }
| "=" { Parser.PREDSYM T_bool.Eq }
| "!=" { Parser.PREDSYM T_bool.Neq }
| ":" { Parser.COLON }
| ";" { Parser.SEMI }
| "." { Parser.PERIOD }
| "," { Parser.COMMA }
| "|" { Parser.BAR }
| "forall" { Parser.BINDER Forall }
| "exists" { Parser.BINDER Exists }
| "s.t." | "where" { Parser.WHERE }
| "(" { Parser.LPAREN }
| ")" { Parser.RPAREN }
| "[" { Parser.LBRACKET }
| "]" { Parser.RBRACKET }

(* see lib/muCLP/lexer.mll: '!' must not be an identifier character *)
| ['a'-'z''A'-'Z''#''_']['a'-'z''A'-'Z''0'-'9'''''_''#']*
    {
      let str = Lexing.lexeme lexbuf in
      Parser.ID str
    }
| '@'['1'-'9']['0'-'9']*
    {
      let str = Lexing.lexeme lexbuf in
      Parser.ID str
    }

| (('0'|['1'-'9']['0'-'9']*)'.'['0'-'9']*)
    {
      let str = Lexing.lexeme lexbuf in
      Parser.REALL str
    }

| ('0'|['1'-'9']['0'-'9']*)
    {
      let str = Lexing.lexeme lexbuf in
      Parser.INTL (int_of_string str)
    }

| eof { Parser.EOF }
| _ { raise (SyntaxError ("Unexpected char: " ^ Lexing.lexeme lexbuf)) }

and comment openingpos = parse
| '\n'
    { Lexing.new_line lexbuf; comment openingpos lexbuf }
| "*/"
    { () }
| eof {
    raise
      (SyntaxError
        (sprintf
          "%d:%d:syntax error: unterminated comment."
          openingpos.pos_lnum (openingpos.pos_cnum - openingpos.pos_bol + 1)
        )
      )
  }
| _ { comment openingpos lexbuf }
