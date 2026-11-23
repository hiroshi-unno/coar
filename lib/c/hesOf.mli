val hes_of_cctl :
  ?semantics:LTS.TemporalSemantics.t ->
  print:(string lazy_t -> unit) ->
  CSyntax.cctl ->
  MuCLP.Problem.t

val hes_of_chmes :
  ?semantics:LTS.TemporalSemantics.t ->
  print:(string lazy_t -> unit) ->
  CSyntax.chmes ->
  MuCLP.Problem.t
