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
   file defaults to the reading the user chose for the files they name
   ([Problem.file_block_reading], sequential unless chosen otherwise), and a
   string to the sequential one, since the strings read here are what
   CoAR's own translators write for T2's reading.  A syntax error becomes an
   [Error] carrying the source position. *)
open Core
open Common.Util
open Common.Combinator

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
    ~integers lexbuf =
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
        Ok (Problem.typeinf ~integers @@ main T2Lexer.token lexbuf blocks)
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

let from_file ?division ?(blocks = !Problem.file_block_reading) ~integers
    filename =
  In_channel.with_file filename ~f:(fun channel ->
      parse_from_lexbuf ?division ~blocks ~integers
        (Lexing.from_channel channel))

let from_string ?division ?(blocks = Problem.Sequential) ~integers =
  Lexing.from_string >> parse_from_lexbuf ?division ~blocks ~integers
