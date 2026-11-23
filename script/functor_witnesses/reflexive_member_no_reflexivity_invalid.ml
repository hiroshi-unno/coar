(* A bundle for reflexive_member_no_reflexivity_invalid.ml: X's equality answers
   false everywhere (EQ_ANY has no contract), Y's weight is 0 (non-negative), so
   main 0 0 fails at its first assertion. *)
module X_witness = struct
  type a = int
  let eq _ _ = false
end

module Y_witness = struct
  type b = int
  let w _ = 0
end

let () =
  let module M = MemTotal (X_witness) (Y_witness) in
  M.main 0 0
