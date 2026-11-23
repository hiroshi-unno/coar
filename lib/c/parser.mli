open Core

(* Each entry point reads a C program with a temporal property and returns the
   muCLP problem whose validity is the property.  The [_with] versions read it
   as [semantics] states, the others as [LTS.TemporalSemantics.default]; a
   value of [semantics] the mode cannot state is refused with
   [Common.Refusal.Refused]. *)

val from_cctl_file :
  print:(string lazy_t -> unit) -> string -> (MuCLP.Problem.t, Error.t) result

val from_cltl_file :
  print:(string lazy_t -> unit) -> string -> (MuCLP.Problem.t, Error.t) result

val parse_cctl :
  print:(string lazy_t -> unit) -> string -> (MuCLP.Problem.t, Error.t) result

val parse_cltl :
  print:(string lazy_t -> unit) -> string -> (MuCLP.Problem.t, Error.t) result

val from_cctl_file_with :
  semantics:LTS.TemporalSemantics.t ->
  print:(string lazy_t -> unit) ->
  string ->
  (MuCLP.Problem.t, Error.t) result

val from_cltl_file_with :
  semantics:LTS.TemporalSemantics.t ->
  print:(string lazy_t -> unit) ->
  string ->
  (MuCLP.Problem.t, Error.t) result

val parse_cctl_with :
  semantics:LTS.TemporalSemantics.t ->
  print:(string lazy_t -> unit) ->
  string ->
  (MuCLP.Problem.t, Error.t) result

val parse_cltl_with :
  semantics:LTS.TemporalSemantics.t ->
  print:(string lazy_t -> unit) ->
  string ->
  (MuCLP.Problem.t, Error.t) result
