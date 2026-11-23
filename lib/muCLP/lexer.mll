{
  open Core
  open Ast.LogicOld

  exception SyntaxError of string

  (* the code ocamllex generates for a rule that binds parts of its lexeme
     ([as]) calls [Array.make], which Core's [Array] does not have; no action
     here uses [Array] *)
  module Array = Stdlib.Array

  (* a bit-vector width as the term printer writes it: its number of bits,
     or [?] for a width the term does not carry (the [None] of [T_bv.size],
     read as 32 bits, [T_bv.default_bits], wherever a width is needed) *)
  let bv_width = function "?" -> None | w -> Some (Int.of_string w)

  (* a signedness as the term printer writes it: [s], [u], or [?] for none
     (the [None] of [T_bv.signed]) *)
  let bv_signed = function
    | "s" -> Some true
    | "u" -> Some false
    | _ -> None
}

let bv_w = ['0'-'9']+ | '?'
let bv_s = ['s' 'u' '?']

rule main = parse
  (* ignore spacing and newline characters *)
  [' ' '\t' '\r']+ { main lexbuf }
| '\n' { Lexing.new_line lexbuf; main lexbuf }
(* a line comment ends before its newline, which the rule above counts, or at
   the end of the input: a file whose last line is a comment without a final
   newline was refused when the comment had to end in one *)
| "//"[^'\n']* { main lexbuf }
| "/*" { comment (Lexing.lexeme_start_p lexbuf) lexbuf; main lexbuf }

| "tt" { Parser.TT }
| "ff" { Parser.FF }
| "true" { Parser.TRUE }
(* The conditional term, as the term printer writes [T_bool.IfThenElse]:
   [if (<x < 0>) then x + 1 else x], parenthesised wherever it is an operand
   or an argument.  Reserved words; no file of the corpus uses them as a
   name. *)
| "if" { Parser.IF }
| "then" { Parser.THEN }
| "else" { Parser.ELSE }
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
| "<=>" { Parser.IFF }
| "=>" { Parser.IMPLY }
(* The real-specific spellings this format's own printer emits.  They must
   come before the bare forms only for readability: ocamllex takes the longest
   match, so ">=." wins over ">=" wherever both apply.  Without these a problem
   over reals could be printed and not read back, which for a format three
   solvers share is a broken contract rather than a missing feature. *)
| ">=." { Parser.PREDSYM T_real.RGeq }
| ">." { Parser.PREDSYM T_real.RGt }
| "<=." { Parser.PREDSYM T_real.RLeq }
| "<." { Parser.PREDSYM T_real.RLt }
| "+." { Parser.RADD }
| "-." { Parser.RMINUS }
| "*." { Parser.RMULT }
| "/." { Parser.RDIV }
| "abs." { Parser.RABS }
(* a real constant prints as `real(q)`, where q is what Zarith writes for a
   rational: an optional sign, digits, and optionally `/` and more digits.
   Lexed whole so that the sort keyword `real` needs no grammar change *)
| "real" '(' ('-'? ['0'-'9']+ ('/' ['0'-'9']+)?) ')'
    {
      let s = Lexing.lexeme lexbuf in
      Parser.REALL (String.sub s ~pos:5 ~len:(String.length s - 6))
    }
(* Arrays: the sort [D ->> E] (SMT-LIB's [(Array D E)]), the read [a[i]],
   [store a i v] and the constant array [const v], which is what the term
   printer writes for them, so a problem with array-valued data prints and
   reads back.  [->>] is longer than [-] and [->] never occurs in this
   grammar, so no input that read before reads differently; [store] and
   [const] become keywords. *)
| "->>" { Parser.ARRAYARROW }
| "[" { Parser.LBRACKET }
| "]" { Parser.RBRACKET }
(* declares a function universally quantified over the whole problem; the
   name is CoAR's SMT-LIB command of that meaning, and no identifier of this
   format contains [-] *)
| "declare-forall-fun" { Parser.DECLFUN }
| "store" { Parser.STORE }
| "const" { Parser.CONST }
(* the term printer writes a Boolean constant standing as a term (the right
   side of [a[i] = true] for an array of Booleans) in angle brackets; read
   whole, as longer than [<], they are the constants [tt] and [ff] *)
| "<true>" { Parser.TT }
| "<false>" { Parser.FF }
(* Any other Boolean term the term printer writes as [<phi>], the formula
   [phi] standing as a term (an argument of sort bool, an operand of [=]),
   and it adds parentheses wherever the term is an operand or an argument:
   [P x (<y = 0>)], [b = (<not (n = 0)>)], and [a[<phi>]] in an index.
   [(<] and [[<] cannot occur otherwise, since no phrase starts with [<],
   and [>)] and [>]] cannot either, since [>] needs a right operand; so the
   brackets are read as these four tokens and [phi] between them by the
   formula grammar, comparisons with [<] and [>] included.  ocamllex takes
   the longest match, so [(<true>)] is read through them too, as the same
   constant. *)
| "(<" { Parser.LBOOLTERM }
| ">)" { Parser.RBOOLTERM }
| "[<" { Parser.LBRACKETBOOLTERM }
| ">]" { Parser.RBRACKETBOOLTERM }
(* The explicit integer-to-real conversion: [to_real] is SMT-LIB's name, and
   [int_to_real] is how this format's printer writes the same function, so a
   printed problem reads back.  Both are reserved words; no other phrase of the
   grammar converts between the two sorts. *)
| "to_real" | "int_to_real" { Parser.TOREAL }
(* Bit-vectors, in exactly the spellings the term printer writes for
   [T_bv]'s symbols, so that a problem over bit-vectors (the direct route's
   bit-vector reading of a C program, an LTS read in bit-vector mode)
   prints and reads back as itself.  Each spelling carries the symbol's
   width and, where it has one, its signedness ([s], [u], or [?] for none),
   and the token carries the symbol itself, so neither is re-derived:
     sort      [bv32]  (read in the grammar from the identifier, so that
               [bv32] stays usable as a name) and [bv?]
     literal   [0b0101] (its width is its number of digits) and [?0b0101]
               (no width: the printer writes the default width's digits)
     infix     [add32 sub32] at the level of [+], and [mul32 sdiv32 udiv32
               srem32 urem32 smod32] at the level of [*]
     prefix    [not32 neg32 extract32[7:0] sext32+8 zext32+8 int_to_bv32
               bv_to_sint32 bv_to_uint32] with one argument, and [and32 or32
               xor32 nand32 nor32 xnor32 shl32 lshr32 ashr32 concat32,8] with
               two
     compared  [sle32 sge32 slt32 sgt32] and the [u] forms, infix.
   Every one ends in a width or [?], so the bare words ([and], [not], [rem],
   [add]) keep their meaning; the spellings with a width were identifiers
   before, and no [.hes] file of this repository spells one (checked over
   783 files when they became keywords).  They come before the identifier
   rule, which matches them at the same length. *)
| "0b" (['0' '1']+ as d) { Parser.BVL (Some (String.length d), d) }
| "?0b" (['0' '1']+ as d) { Parser.BVL (None, d) }
| "bv?" { Parser.BVSORT None }
| (("add" | "sub") as op) (bv_w as w)
    {
      let size = bv_width w in
      Parser.BVADDSUB
        (if String.equal op "add" then T_bv.BVAdd size else T_bv.BVSub size)
    }
| "mul" (bv_w as w) { Parser.BVMULDIV (T_bv.BVMul (bv_width w)) }
| "smod" (bv_w as w) { Parser.BVMULDIV (T_bv.BVSMod (bv_width w)) }
| (bv_s as s) (("div" | "rem") as op) (bv_w as w)
    {
      let size = bv_width w and signed = bv_signed (String.make 1 s) in
      Parser.BVMULDIV
        (if String.equal op "div" then T_bv.BVDiv (size, signed)
         else T_bv.BVRem (size, signed))
    }
| "not" (bv_w as w) { Parser.BVUNARY (T_bv.BVNot (bv_width w)) }
| "neg" (bv_w as w) { Parser.BVUNARY (T_bv.BVNeg (bv_width w)) }
| "extract" (bv_w as w) '[' (['0'-'9']+ as h) ':' (['0'-'9']+ as l) ']'
    {
      Parser.BVUNARY
        (T_bv.BVEXTRACT (bv_width w, Int.of_string h, Int.of_string l))
    }
| (("sext" | "zext") as op) (bv_w as w) '+' (['0'-'9']+ as e)
    {
      let size = bv_width w and ext = Int.of_string e in
      Parser.BVUNARY
        (if String.equal op "sext" then T_bv.BVSEXT (size, ext)
         else T_bv.BVZEXT (size, ext))
    }
| "int_to_bv" (bv_w as w) { Parser.BVUNARY (T_irb.IntToBV (bv_width w)) }
| "bv_to_" (bv_s as s) "int" (bv_w as w)
    {
      Parser.BVUNARY
        (T_irb.BVToInt (bv_width w, bv_signed (String.make 1 s)))
    }
| (("and" | "or" | "xor" | "nand" | "nor" | "xnor" | "shl" | "lshr" | "ashr")
   as op) (bv_w as w)
    {
      let size = bv_width w in
      Parser.BVBINARY
        (match op with
         | "and" -> T_bv.BVAnd size
         | "or" -> T_bv.BVOr size
         | "xor" -> T_bv.BVXor size
         | "nand" -> T_bv.BVNand size
         | "nor" -> T_bv.BVNor size
         | "xnor" -> T_bv.BVXnor size
         | "shl" -> T_bv.BVSHL size
         | "lshr" -> T_bv.BVLSHR size
         | _ -> T_bv.BVASHR size)
    }
| "concat" (bv_w as w1) ',' (bv_w as w2)
    { Parser.BVBINARY (T_bv.BVCONCAT (bv_width w1, bv_width w2)) }
| (bv_s as s) (("le" | "ge" | "lt" | "gt") as op) (bv_w as w)
    {
      let size = bv_width w and signed = bv_signed (String.make 1 s) in
      Parser.PREDSYM
        (match op with
         | "le" -> T_bv.BVLeq (size, signed)
         | "ge" -> T_bv.BVGeq (size, signed)
         | "lt" -> T_bv.BVLt (size, signed)
         | _ -> T_bv.BVGt (size, signed))
    }
| "-" { Parser.MINUS }
| "+" { Parser.ADD }
| "*" { Parser.MULT }
(* Integer division and remainder are SMT-LIB's: [/], [div], [%] and [mod]
   are the Euclidean pair (the remainder is never negative, and
   [a = b * (a div b) + a mod b]), as Z3 and every SMT-LIB reader take them.
   Both members change together, so a file's quotient and remainder stay one
   consistent pair.  The other rounding modes have spellings of their own,
   which are what this format's printer writes for a term a frontend built
   with them (a C or T2 program's [/] and [%] are truncated): [tdiv]/[rem]
   (also [trem]) truncated, [fdiv]/[frem] flooring, [cdiv]/[crem] ceiling,
   and [ediv]/[erem] the printer's own spelling of the Euclidean pair.  So
   the printed form of every integer division reads back as the same
   operation. *)
| "/" | "div" | "ediv" { Parser.DIV Ast.Value.Euclidean }
| "%" | "mod" | "erem" { Parser.MOD Ast.Value.Euclidean }
| "tdiv" { Parser.DIV Ast.Value.Truncated }
| "rem" | "trem" { Parser.MOD Ast.Value.Truncated }
| "fdiv" { Parser.DIV Ast.Value.Flooring }
| "frem" { Parser.MOD Ast.Value.Flooring }
| "cdiv" { Parser.DIV Ast.Value.Ceiling }
| "crem" { Parser.MOD Ast.Value.Ceiling }
| ">=" { Parser.PREDSYM (T_num.NGeq (Ast.Ident.mk_fresh_svar ())) }
| ">" { Parser.PREDSYM (T_num.NGt (Ast.Ident.mk_fresh_svar ())) }
| "<=" { Parser.PREDSYM (T_num.NLeq (Ast.Ident.mk_fresh_svar ())) }
| "<" { Parser.PREDSYM (T_num.NLt (Ast.Ident.mk_fresh_svar ())) }
| "=" { Parser.PREDSYM T_bool.Eq }
| "!=" { Parser.PREDSYM T_bool.Neq }
| ":" { Parser.COLON }
| ";" { Parser.SEMI }
| "forall" { Parser.BINDER Forall }
| "exists" { Parser.BINDER Exists }
| "s.t." | "where" { Parser.WHERE }
| "." { Parser.DOT }
| "(" { Parser.LPAREN }
| ")" { Parser.RPAREN }

(* '!' is the negation token, not an identifier character: with it in this
   class, [x!=y] lexed as the identifier [x!] followed by [=] *)
(* An identifier may be spelled like a name this process draws itself
   ([#tvar] followed by digits), since '#' is an identifier character here.
   Contract: once an identifier is lexed, [Ident.mk_fresh_tvar] never returns
   it.  Every identifier steps the fresh-name counter past itself as it is
   read, as the SMT-LIB reader does for every atom of its input; the
   grammar's actions draw no term variable, so the whole input has stepped
   the counter before the first name is drawn after parsing (type inference,
   the optimizer, the reductions).  Without this, a binder of the input
   spelled [#tvar<n>] and a copy or flag a reduction draws later as
   [#tvar<n>] would be one variable, and a substitution that relies on its
   own names being fresh would capture.  On an input spelling no such name
   the counter is untouched. *)
(* '@' may follow the first character: the transition-system translation
   names a location's predicate [state_<function>@<label>], and the printer
   writes that name back as it is, so a printed problem reads again only if
   the reader takes it.  '@' is no token of this grammar. *)
| ['a'-'z''A'-'Z''#''_']['a'-'z''A'-'Z''0'-'9'''''_''#''@']*
    {
      let str = Lexing.lexeme lexbuf in
      Ast.Ident.avoid_tvar (Ast.Ident.Tvar str);
      Parser.ID str
    }

| (('0'|['1'-'9']['0'-'9']*)'.'['0'-'9']*)
    {
      let str = Lexing.lexeme lexbuf in
      Parser.REALL str
    }

(* an integer literal is unbounded, as in SMT-LIB: it is passed on as its
   digits and read by Zarith, since a native [int] overflows past 2^62 *)
| ('0'|['1'-'9']['0'-'9']*)
    {
      let str = Lexing.lexeme lexbuf in
      Parser.INTL str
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
