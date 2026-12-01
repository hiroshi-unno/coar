(* Reader for labelled transition systems in T2's input format.
   [integers] is how the file's integer variables and arithmetic are read
   ([Ast.IntegerReading]: as mathematical integers or as bit-vectors of the
   width a [TYPE] line states, the reading's [default_width] where it states
   none); it is
   the reader's argument and is held by nothing after the read, so two reads
   in one process may read differently.
   [division] is how [/] is read in a file with a [BUCHI] line
   ([Problem.division]; a file without one is T2's, whose [/] truncates).
   [blocks] is how a block's commands are read ([Problem.block_reading]): a
   file and a string default to the sequential reading; a frontend whose
   configuration chooses another reading passes it explicitly.  Strings
   produced by CoAR's own translators therefore keep T2's sequential reading,
   while independent frontend calls cannot exchange a process-global mode.
   [fold_wraps] (default true) folds, under the mathematical reading, each
   range reduction a C-to-T2 converter wrote as a two-sided diamond of
   guards into one assignment ([Problem.fold_wrap_diamonds]); the result has
   the same runs projected on the other locations and variables, so a
   caller whose property may name a location or a variable of the diamond
   (a mu-calculus or relational formula) passes false.
   A syntax error becomes an
   [Error] carrying the source position. *)
open Core
open Common.Util

(* the grammar's two instances, one per reading *)
module Mathematical_parser = T2Parser.Make (struct
  let bit_vector = false
end)

(* [Problem.division] is read after the generated parser returns, during type
   inference.  Keep installing it and consuming the parsed system in one
   critical section so concurrent files cannot exchange division modes. *)
let grammar_state_lock = Stdlib.Mutex.create ()
(* global-ok: serializes the generated parser's process-global division mode *)

module Bit_vector_parser = T2Parser.Make (struct
  let bit_vector = true
end)

let parse_from_lexbuf ?(division = Problem.Exact) ?(blocks = Problem.Sequential)
    ?(fold_wraps = true) ~integers lexbuf =
  Stdlib.Mutex.protect grammar_state_lock (fun () ->
      Problem.division := division;
      let main, is_syntax_error =
        match integers with
        | Ast.IntegerReading.Mathematical ->
            ( Mathematical_parser.main,
              function Mathematical_parser.Error -> true | _ -> false )
        | Ast.IntegerReading.Bit_vector _ ->
            ( Bit_vector_parser.main,
              function Bit_vector_parser.Error -> true | _ -> false )
      in
      try
        let lts = Problem.typeinf ~integers @@ main T2Lexer.token lexbuf blocks in
        Ok
          (match integers with
          | Ast.IntegerReading.Mathematical when fold_wraps ->
              fst (Problem.fold_wrap_diamonds lts)
          | _ -> lts)
      with
      | exn when is_syntax_error exn ->
          Result.fail
          @@ Error.of_string
               (sprintf "%s: syntax error"
                  (LexingHelper.get_position_string lexbuf))
      | Problem.Malformed error ->
          Result.fail
          @@ Error.of_string
               (sprintf "%s: %s"
                  (LexingHelper.get_position_string lexbuf)
                  error)
      | T2Lexer.SyntaxError error ->
          Result.fail
          @@ Error.of_string
               (sprintf "%s: syntax error: %s"
                  (LexingHelper.get_position_string lexbuf)
                  error))

(* The draws of width-typed variables under the integer reading.

   A T2 file translated from C (llvm2kittel's, llvm2lts') writes every input
   of the program as an unbounded [nondet ()], and under the integer reading
   a value of an n-bit variable is its in-range signed representative, the
   integer in [-2^(n-1), 2^(n-1)) with the program's n bits (the contract of
   the grammar's width operators).  An unbounded draw breaks that contract:
   a 32-bit [n := nondet ()] could hold 2^31, which the C program's [int n]
   never does.  So a draw assigned to a variable whose width the file
   determines ([Problem.determined_widths], read from the bit-vector reading
   of the same text) draws exactly the signed n-bit values
   ([Problem.confine_draws]), as the C semantics of an input confines it to
   its type's range.  A variable whose width the file does not determine
   keeps its unbounded draw: a file with no width operator and no [TYPE] line
   is an integer program, and none of its variables is bounded.

   The bit-vector reading is a second parse of the text, made only when the
   text holds a width operator or a [TYPE] line (no width can be determined
   otherwise) and the integer reading has an unsized draw.  A text the
   bit-vector grammar refuses determines no width, so its draws stay
   unbounded, as before this bound existed. *)
let width_keywords = [ "sign_extend"; "zero_extend"; "extract"; "bv2real"; "TYPE" ]

let confine_draws ?(division = Problem.Exact) ~blocks ~integers text lts =
  match integers with
  | Ast.IntegerReading.Bit_vector _ -> lts
  | Ast.IntegerReading.Mathematical ->
      let has_unsized_draw =
        let (_, _, _, _, trans, _) : Problem.lts = lts in
        let rec draw = function
          | Problem.Subst (_, Ast.LogicOld.Term.Var (x, _, _)) ->
              let n = Ast.Ident.name_of_tvar x in
              String.is_prefix n ~prefix:Problem.nondet_prefix
              && not (String.mem n '_')
          | Problem.Seq (c1, c2) | Problem.Choice (c1, c2) -> draw c1 || draw c2
          | _ -> false
        in
        List.exists trans ~f:(fun (_, c, _) -> draw c)
      in
      if
        (not has_unsized_draw)
        || not
             (List.exists width_keywords ~f:(fun substring ->
                  String.is_substring text ~substring))
      then lts
      else
        let widths =
          try
            Stdlib.Mutex.protect grammar_state_lock (fun () ->
                Problem.division := division;
                Problem.determined_widths
                  (Bit_vector_parser.main T2Lexer.token
                     (Lexing.from_string text) blocks))
          with exn_ when not (Common.Timer.is_async exn_) -> Map.Poly.empty
        in
        Problem.confine_draws widths lts

let from_string ?division ?(blocks = Problem.Sequential) ?fold_wraps ~integers
    text =
  Result.map
    (parse_from_lexbuf ?division ~blocks ?fold_wraps ~integers
       (Lexing.from_string text))
    ~f:(confine_draws ?division ~blocks ~integers text)

let from_file ?division ?(blocks = Problem.Sequential) ?fold_wraps ~integers
    filename =
  from_string ?division ~blocks ?fold_wraps ~integers
    (In_channel.read_all filename)
