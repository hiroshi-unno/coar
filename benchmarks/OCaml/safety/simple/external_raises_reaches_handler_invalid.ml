(* The external [lookup] declares that a call may raise [Not_found].  [main]
   handles [Not_found] with a clause that fails, so the program is unsafe
   when a call of [lookup] may raise what it declares: invalid under
   cgen_config.external_exceptions = Declared_exceptions.  Under the default
   reading, No_exceptions, no call of an external raises, the attribute is
   not read, the handler clause is unreachable and [main] has the asserted
   type (valid). *)
external lookup : int -> int = "unknown" [@@raises Not_found]

let main x =
  try lookup x with
  | Not_found ->
      assert false;
      0

[@@@assert "typeof(main) <: int -> int"]
