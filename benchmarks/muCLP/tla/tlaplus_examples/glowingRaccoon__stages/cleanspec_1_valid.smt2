; The problem "cleanSpec_1" of the TLA+ specification benchmarks/TLA/tlaplus-examples/glowingRaccoon__stages/stages.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(assert (forall ((DNA Int) (PRIMER Int))
  (=> true (and (= 0 0) (= PRIMER PRIMER) (= DNA DNA) (= 0 0) (= 0 0)))))
(check-sat)
