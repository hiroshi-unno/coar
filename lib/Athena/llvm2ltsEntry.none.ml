(* The stub selected when the optional library llvm2lts is not built, that
   is, when LLVM 19's OCaml bindings (opam package llvm, version 19) were not
   installed at build time. *)

let available = false

type mode = Bv | Int | Int_bitwise | Int_wrap_unsigned | Int_wrap_all
type property = Unreach_call | Termination
type data_model = LP64 | ILP32
type answer =
  | T2 of {
      text : string;
      floats_held : bool;
      externals_widened : bool;
      assumptions : string list;
    }
  | Failed of string

let translate ?unbounded_nondet:_ ?nondet_any:_ ?assume_exits:_ ?external_may_not_return:_
    ?signed_overflow_stops:_ ?signed_overflow_arbitrary:_ ?hoist:_ ?accumulator_recursion:_ ?simplifycfg:_
    ?external_no_effect:_ ?floats_havoc:_ ?wrap_cases:_ ~data_model:_ ~mode:_ ~property:_ _ =
  Core.Or_error.error_string
    "Athena's LTS translation (llvm2lts, route Llvm2lts) was not built into \
     this CoAR: LLVM 19's OCaml bindings were absent when it was built. \
     Install them with opam, either llvm.19-shared together with the \
     system's LLVM 19 development package (e.g. llvm-19-dev), or \
     llvm.19-static for a self-contained build, then rebuild CoAR (dune \
     build main.exe)."
