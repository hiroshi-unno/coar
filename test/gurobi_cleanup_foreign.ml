(* The fixture adapter imports exactly this one foreign operation. *)
let foreign name _signature =
  if name <> "GRBsetdblattr" then failwith "unexpected foreign symbol";
  fun (_model : int) (_name : string) (_value : float) -> 0
