{
  open RtypeParser

  (* Where the lexer is inside the binder list of a quantifier ([_forall] or
     [_exists] up to its [.]): [Some d] at nesting depth [d] of parentheses
     and braces opened since the quantifier, [None] outside.  A binder name
     there is lexed as [BIND_IDENT] (the name with its [:]), so that the
     parser can end the previous binder's sort before it: with an ordinary
     [IDENT], [_forall l:list ret:int.] read [list ret] as a type application
     (the parser sees one token ahead, and type application is a postfix
     [IDENT]), and a quantifier with more than one sorted binder could not be
     written at all.  Only depth 0 counts, so the [x:] of a dependent arrow
     [(x:int) -> ...] or a refinement [{x:int | ...}] inside a binder's sort
     stays an [IDENT].  Reset at every quantifier and at the end of input. *)
  let binder_depth : int option ref = ref None
  let opened () = binder_depth := Option.map (fun d -> d + 1) !binder_depth
  let closed () =
    binder_depth :=
      match !binder_depth with Some d when d > 0 -> Some (d - 1) | _ -> None
}

let space = [' ' '\t' '\r']
let digit = ['0'-'9']
let lalpha = ['A'-'Z']
let salpha = ['a'-'z']
let lsnum = digit | lalpha | salpha | '\'' | '_'

rule token = parse
  | '.' { if !binder_depth = Some 0 then binder_depth := None; DOT }
  | ',' { COMMA }
  | ':' { COLON }
  | ';' { SEMICOLON }
  | '(' { opened (); LPAREN }
  | ')' { closed (); RPAREN }
  | '{' { opened (); LBRA }
  | '}' { closed (); RBRA }
  (*| '[' { LBRACKET }
  | ']' { RBRACKET }
  | "[|" { LABRA }
  | "|]" { RABRA }

  | "//" { SLASLA }*)

  | '&' { AMP }
  | '|' { VERT }
  | '!' { EXC }
  | '?' { QUESTION }
  | '$' { APPLY }

  (*| "mu" { MU }
  | "nu" { NU }*)
  | "_forall" { binder_depth := Some 0; FORALL }
  | "_exists" { binder_depth := Some 0; EXISTS }
  | "not" { NOT }
  | "&&" { AND }
  | "||" { OR }
  | "=>" { IMP }
  | "<=>" { IFF }
  | '=' { EQUAL }
  | "<>" { NOTEQUAL }
  (*| "==" { EQEQ }*)

  | '<' { LT }
  | '>' { GT }
  | "<=" { LEQ }
  | ">=" { GEQ }

  | '+' { ADD }
  | '-' { SUB }
  | '*' { AST }
  | '/' { DIV }
  | "+." { FADD }
  | "-." { FSUB }
  | "*." { FMUL }
  | "/." { FDIV }
  | "mod" { MOD }
  | "::" { COLCOL }
  | "[]" | lalpha lsnum* { CONST (Lexing.lexeme lexbuf) }

  | "eps" { EPSILON }
  | "ev" { EVENT }
  | "++" { PLUSPLUS }

  (*| "^" { SCOMP }
  | "(=" { SUBSET }
  | "**" { SINTERSECT }
  | "--" { SDIFF }*)
  | "{}" { SEMPTY }
  | "|>" { RTRI }
  | "_" { WILDCARD }

  | "_is_" lalpha lsnum* | "_is_[]" | "_is_::" {
    let str = Lexing.lexeme lexbuf in
    RECOGNIZER (String.sub str 4 (String.length str - 4))
  }

  | "_get_" lalpha lsnum*  "_" digit+ | "_get_::_" digit+ {
    let str = Lexing.lexeme lexbuf in
    let sn = String.length str in
    let mn = String.rindex str '_' in
    let id = String.sub str 5 (mn - 5) in
    let n = String.sub str (mn + 1) (sn - mn -1) in
    ACCESSOR (id,int_of_string n)
  }

  (*| "_size_" lsnum+ "_" lsnum* {
    let str = Lexing.lexeme lexbuf in
    let sn = String.length str in
    let mn = String.rindex str '_' in
    let size_id = String.sub str 6 (mn - 6) in
    let adt_id = String.sub str (mn + 1) (sn - mn -1) in
    SIZE (size_id, adt_id)
  }

  | "size_" lsnum* {
    let str = Lexing.lexeme lexbuf in
    let adt_id = String.sub str 5 (String.length str - 5) in
    SIZE ("size", adt_id)
  }*)

  | "true" { BOOL true }
  | "false" { BOOL false }
  | "tt" { TRUE }
  | "ff" { FALSE }
  | "$proj" { PROJ }
  | "abs" { ABS }
  | "int_of_float" { ToInt }
  | "float_of_int" { ToReal }
  | "sqrt" { SQRT }

  | digit+ {
    let str = Lexing.lexeme lexbuf in
    INT (int_of_string str)
  }

  | digit+ '.' digit* (['e''E'] ['+''-']? ['0'-'9']+)? {
    let str = Lexing.lexeme lexbuf in
    FLOAT (float_of_string str)
  }

  (*| "?" lsnum* { UNKNOWN (Lexing.lexeme lexbuf) }*)

  (* "in" is live: the parser's [term IN eff] rule reads temporal specifications
     [x in ev(a) ev(b)*] (the token had been left in
     this commented block, so every benchmarks/OCaml/temporal file failed with
     MenhirBasics.Error) *)
  | "in" { IN }
  (* marks a dependent arrow's parameter as a pure function: [(f : pure int -> int) -> ...] *)
  | "pure" { PURE }
  (*| "let" { LET }
  | "<-" { LARROW }
  | ":=" { COLEQ }

  | ":-" { COLMIN }
  | "?-" { QMIN }

  | "|-" { TURNSTILE }*)
  | "<:" { SUBTYPE }
  | "->" { ARROW }

  (*| "template" { TEMPLATE }*)
  | "max" { MAXIMIZE }
  | "min" { MINIMIZE }
  (*| "prioritize" { PRIORITIZE }*)

  | "typeof" | "type_of" { TYPEOF }
  | "fineffectof" | "fin_effect_of" { FINEFFECTOF }
  | "infeffectof" | "inf_effect_of" { INFEFFECTOF }

  (* a name followed by a single [:] (not [::]): a binder name when the
     lexer is at depth 0 of a quantifier's binder list (see [binder_depth]);
     anywhere else the input after the name is put back and the name is
     lexed alone, as the rules above and below would lex it *)
  | (salpha lsnum* as id) [' ' '\t']* ':' [^ ':'] {
    if !binder_depth = Some 0 then begin
      (* put back the character after the [:] *)
      lexbuf.Lexing.lex_curr_pos <- lexbuf.Lexing.lex_curr_pos - 1;
      lexbuf.Lexing.lex_curr_p <-
        { lexbuf.Lexing.lex_curr_p with
          Lexing.pos_cnum = lexbuf.Lexing.lex_curr_p.Lexing.pos_cnum - 1 };
      BIND_IDENT id
    end else begin
      let n = String.length id in
      lexbuf.Lexing.lex_curr_pos <- lexbuf.Lexing.lex_start_pos + n;
      lexbuf.Lexing.lex_curr_p <-
        { lexbuf.Lexing.lex_start_p with
          Lexing.pos_cnum = lexbuf.Lexing.lex_start_p.Lexing.pos_cnum + n };
      token (Lexing.from_string id)
    end
  }
  | salpha lsnum* { IDENT (Lexing.lexeme lexbuf) }
  | salpha lsnum* ('['':' digit+ ']')* { IDENT_T (Lexing.lexeme lexbuf) }

  | "'" ( '_' | ['a'-'z'] ) ['a'-'z' 'A'-'Z' '0'-'9' '_']* as id { TYPEVAR id }

  | eof { binder_depth := None; EOF }

  | space+ { token lexbuf }
  | '\n' { Lexing.new_line lexbuf; token lexbuf }

  | "(*" { comment lexbuf; token lexbuf}

  | _ { failwith "Lexical error" }
and comment = parse
  | '\n' { Lexing.new_line lexbuf; comment lexbuf }
  | "*)" { () }
  | "(*" { comment lexbuf; comment lexbuf }
  | eof { failwith "unterminated comment" }
  | _ { comment lexbuf }
