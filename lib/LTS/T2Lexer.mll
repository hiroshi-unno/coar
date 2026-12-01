{
  open T2Tokens

  exception SyntaxError of string

  let float_of_string_safe ?(convert = Q.of_string) s =
    try convert s
    with Invalid_argument _ -> raise (SyntaxError ("Invalid float: " ^ s))
}

let space = ' ' | '\t'
let newline = '\r' | '\n' | "\r\n"
let digit = ['0'-'9']
let alpha = ['A'-'Z' 'a'-'z']
(*let operator = '+' | '-' | '*' | '/' | '%'
let comp = "==" | ">=" | '<' | "<=" | '<'*)

rule token = parse
| "START" { START }
| "TYPE" { TYPE }
| "ERROR" { ERROR }
| "FROM" { FROM }
| "TO" { TO }
| "AT" { AT }
| "CUTPOINT" { CUTPOINT }
| "SHADOW" { SHADOW }
(* LTL-VerP's extension of T2 (FM 2024 artifact): [BUCHI: {l, ...};] names the
   Buechi locations and [PRE: {cond};] the initial condition *)
| "BUCHI" { BUCHI }
| "PRE" { PRE }
| '{' { LBRACE }
| '}' { RBRACE }
| ':' { COLON }
| ';' { SEMICOLON }
| ',' { COMMA }
| "skip" { SKIP }
| "assume" { ASSUME }

| "sbv2real" { SBV_TO_REAL }
| "ubv2real" { UBV_TO_REAL }
| "int2real" { INT_TO_REAL }
| "real2int" { REAL_TO_INT }

| "nondet" { NONDET }
| "nondet_char" { NONDET_CHAR }
| "nondet_short" { NONDET_SHORT }
| "nondet_int" { NONDET_INT }
| "nondet_long" { NONDET_LONG }
| "nondet_uchar" { NONDET_UCHAR }
| "nondet_ushort" { NONDET_USHORT }
| "nondet_uint" { NONDET_UINT }
| "nondet_ulong" { NONDET_ULONG }

| "shl" { SHL }
| "lshr" { LSHR }
| "ashr" { ASHR }
| "or" { BITOR }
| "and" { BITAND }

| "const_array" { CONST_ARRAY }
| "select_array" { SELECT_ARRAY }
| "store_array" { STORE_ARRAY }
| "select_tuple" { SELECT_TUPLE }
| "constr_tuple" { CONSTR_TUPLE }

| "bv" { BV }

| "extract" { EXTRACT }
| "sign_extend" { SEXT }
| "zero_extend" { ZEXT }

| "sdiv" { SDIV }
| "udiv" { UDIV }
| "srem" { SREM }
| "urem" { UREM }
| "sgt" { SGT }
| "ugt" { UGT }
| "slt" { SLT }
| "ult" { ULT }
| "sge" { SGE }
| "uge" { UGE }
| "sle" { SLE }
| "ule" { ULE }

(* The digits as they are: a literal is read at arbitrary precision by
   T_num.mk_value, and only the positions that need a small integer (a width,
   an extract bound, a location number) convert it. *)
| digit+ { INT (Lexing.lexeme lexbuf) }
| (alpha | '_') (digit | alpha | '_' | '.')* ('!' digit+)? { VAR (Lexing.lexeme lexbuf) }

| '\'' ['a'-'z' 'A'-'Z' '0'-'9'] '\''
  { CHAR (Lexing.lexeme_char lexbuf 1) }
| '\'' '\\' 'n' '\''
  { CHAR '\n' }
| '\'' '\\' 't' '\''
  { CHAR '\t' }
| '\'' '\\' 'r' '\''
  { CHAR '\r' }
| '\'' '\\' '\\' '\''
  { CHAR '\\' }
| '\'' '\\' '\'' '\''
  { CHAR '\'' }
| '\'' '\\' '\"' '\''
  { CHAR '\"' }
| '\'' '\\' '0' '\''
  { CHAR '\000' } (* NULL *)
| '\'' '\\' 'x' ['0'-'9''a'-'f''A'-'F']+ '\''
  { CHAR (char_of_int (int_of_string ("0x" ^ Lexing.lexeme lexbuf))) }
| '\'' '\\' ['0'-'7']+ '\''
  { CHAR (char_of_int (int_of_string ("0" ^ Lexing.lexeme lexbuf))) }

| ['0'-'9']+ '.' ['0'-'9']* ('e' | 'E') ('+' | '-')? ['0'-'9']+
  { FLOAT (float_of_string_safe @@ Lexing.lexeme lexbuf) }
| ['0'-'9']+ '.' ['0'-'9']*
  { FLOAT (float_of_string_safe @@ Lexing.lexeme lexbuf) }
| '.' ['0'-'9']+ ('e' | 'E') ('+' | '-')? ['0'-'9']+
  { FLOAT (float_of_string_safe @@ Lexing.lexeme lexbuf) }
| ['0'-'9']+ ('e' | 'E') ('+' | '-')? ['0'-'9']+
  { FLOAT (float_of_string_safe @@ Lexing.lexeme lexbuf) }

| '"' [^'"']* '"' { STRING }
| ":=" { SUBST }
| '(' { LPAREN }
| ')' { RPAREN }
| space { token lexbuf }
| newline { Lexing.new_line lexbuf; token lexbuf }
(* a comment runs to the end of its line, or of the file *)
| "//" [^'\r' '\n']* { token lexbuf }

| '+' { PLUS }
| '-' { MINUS }
| '*' { TIMES }
| '/' { DIV }
| '%' { REM }
| "==" { EQ }
(* a single [=] is equality too, as in T2's own lexer (src/absflex.fsl); the
   longest match keeps [:=], [==], [!=], [<=] and [>=] apart from it *)
| '=' { EQ }
| "!=" { NEQ }
| '>' { GT }
| '<' { LT }
| ">=" { GEQ }
| "<=" { LEQ }
| "&&" | "/\\" { AND }
| "||" | "\\/" { OR }
| "!" { NOT }

| eof {  EOF }
| _ { raise (SyntaxError ("Unexpected char: " ^ Lexing.lexeme lexbuf)) }
