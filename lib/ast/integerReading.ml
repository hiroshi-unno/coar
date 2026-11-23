(* How a frontend reads the integer variables and the integer arithmetic of a
   program it translates: as mathematical integers or as bit-vectors.  One
   axis shared by the readers that offer both readings -- the T2 transition
   system reader (a solver configuration's [t2_integers]) and the direct
   translation of LLVM IR (the LLVM frontend configuration's [integers]) --
   so that the choice is stated the same way, by the same configuration
   value, for each, and never by a problem name or a command-line flag.

   - [Mathematical]: every integer variable is an element of Z and the
     arithmetic has no wrap-around.  A T2 file's [TYPE x: bv(N)] line is not
     read as a width; an operation that only bit-vectors can state (a shift or
     a bitwise [and]/[or] in T2) is a refusal of the input.
   - [Bit_vector d]: every integer variable is a bit-vector, and the
     arithmetic is modular at that width.  The width and signedness of a
     variable or an operation come from the input where it states them (a T2
     [TYPE] line, an LLVM integer type); where it states none they are
     [d.default_width] and [d.default_signed].  LLVM IR states every width, so
     only the T2 reader ever uses them.

   The default is [Mathematical]; [Bit_vector]'s default width and
   signedness, when a configuration states none, are 32 bits and signed. *)

type bit_vector = {
  default_width : int; [@default 32]
      (** the width of a bit-vector whose input states none; positive *)
  default_signed : bool; [@default true]
      (** whether an operation whose input states no signedness is signed *)
}
[@@deriving yojson, eq, show]

type t =
  | Mathematical  (** integers as elements of Z, no wrap-around *)
  | Bit_vector of bit_vector
      (** integers as bit-vectors of the width the input states, or of
          [default_width] where it states none *)
[@@deriving yojson, eq, show]

let default = Mathematical
let default_bit_vector = { default_width = 32; default_signed = true }

(* the reading a Boolean "read as bit-vectors" flag names, with the default
   width and signedness *)
let of_bit_vector b = if b then Bit_vector default_bit_vector else Mathematical
let is_bit_vector = function Bit_vector _ -> true | Mathematical -> false

(* [Error] naming the field for a reading no input can be read under: a
   default width that is not positive *)
let validate = function
  | Bit_vector { default_width; _ } when default_width <= 0 ->
      Error
        (Printf.sprintf "Bit_vector: default_width must be positive, got %d"
           default_width)
  | r -> Ok r
