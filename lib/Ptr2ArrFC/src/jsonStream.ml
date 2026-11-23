(* JSON written as it is made.

   A value is a [Yojson.Safe.t] in which a list may also be a sequence
   ([`Seq]) whose elements are made when the writer reaches them and are
   garbage once written, so that a list of many entries (the record's
   source map has one object per printed statement) is never in memory as a
   tree.  A sequence is read more than once (its head is read to see whether
   it is empty), so making its elements must have no effect.

   [to_channel] writes a value exactly as [Yojson.Safe.pretty_to_channel]
   (Yojson 3.0) writes the same value with every sequence a list: what fits
   on a line stays on one, a list of atoms is wrapped like text, any other
   list or object that does not fit is written one element per line.  The
   boxes and breaks below are that printer's, element for element; the
   layout is part of the format the record's readers were written against. *)

type t =
  [ `Null
  | `Bool of bool
  | `Int of int
  | `Intlit of string
  | `Float of float
  | `String of string
  | `Assoc of (string * t) list
  | `List of t list
  | `Seq of t Seq.t ]

let string_of_string s = Yojson.Safe.to_string (`String s)

(* The shortest of the 16- and 17-digit forms that reads back as [x], with
   ".0" added to one that would read as an integer. *)
let string_of_float x =
  match classify_float x with
  | FP_nan -> "NaN"
  | FP_infinite -> if x > 0. then "Infinity" else "-Infinity"
  | _ ->
      let s1 = Printf.sprintf "%.16g" x in
      let s = if float_of_string s1 = x then s1 else Printf.sprintf "%.17g" x in
      if String.for_all (function '0' .. '9' | '-' -> true | _ -> false) s then s ^ ".0" else s

let is_atom : t -> bool = function
  | `Null | `Bool _ | `Int _ | `Float _ | `String _ | `Intlit _ | `List [] | `Assoc [] -> true
  | `List _ | `Assoc _ -> false
  | `Seq s -> Seq.is_empty s

let rec pp_seq ppx out s =
  match s () with
  | Seq.Nil -> ()
  | Seq.Cons (x, rest) -> pp_rest ppx out x rest

and pp_rest ppx out x rest =
  ppx out x;
  match rest () with
  | Seq.Nil -> ()
  | Seq.Cons (y, rest') ->
      Format.fprintf out "%s@ " ",";
      pp_rest ppx out y rest'

(* [inside_box]: the value follows a field's name in the field's box and
   opens none of its own, so that its closing bracket lines up with the
   name. *)
let rec format ~inside_box out (x : t) =
  match x with
  | `Null -> Format.pp_print_string out "null"
  | `Bool b -> Format.pp_print_bool out b
  | `Int i -> Format.pp_print_string out (string_of_int i)
  | `Float f -> Format.pp_print_string out (string_of_float f)
  | `String s -> Format.pp_print_string out (string_of_string s)
  | `Intlit s -> Format.pp_print_string out s
  | `List [] -> Format.pp_print_string out "[]"
  | `List l -> elements ~inside_box ~atoms:(List.for_all is_atom l) out (List.to_seq l)
  | `Seq s -> (
      match s () with
      | Seq.Nil -> Format.pp_print_string out "[]"
      | Seq.Cons (first, _) when is_atom first ->
          (* whether to wrap it like text depends on every element *)
          format ~inside_box out (`List (List.of_seq s))
      | Seq.Cons _ -> elements ~inside_box ~atoms:false out s)
  | `Assoc [] -> Format.pp_print_string out "{}"
  | `Assoc l ->
      if not inside_box then Format.fprintf out "@[<hv2>";
      Format.fprintf out "{@;<1 0>%a@;<1 -2>}" (pp_seq format_field) (List.to_seq l);
      if not inside_box then Format.fprintf out "@]"

and elements ~inside_box ~atoms out s =
  if not inside_box then Format.fprintf out "@[<hv2>";
  if atoms then
    Format.fprintf out "[@;<1 0>@[<hov>%a@]@;<1 -2>]" (pp_seq (format ~inside_box:false)) s
  else Format.fprintf out "[@;<1 0>@[<hv>%a@]@;<1 -2>]" (pp_seq (format ~inside_box:false)) s;
  if not inside_box then Format.fprintf out "@]"

and format_field out (name, x) =
  Format.fprintf out "@[<hv2>%s: %a@]" (string_of_string name) (format ~inside_box:true) x

let to_channel oc (x : t) =
  let fmt = Format.formatter_of_out_channel oc in
  Format.fprintf fmt "@[<hv2>%a@]@?" (format ~inside_box:true) x
