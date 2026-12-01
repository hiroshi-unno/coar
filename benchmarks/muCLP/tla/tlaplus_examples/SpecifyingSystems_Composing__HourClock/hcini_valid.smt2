; The problem "HCini" of the TLA+ specification benchmarks/TLA/tlaplus-examples/SpecifyingSystems_Composing__HourClock/HourClock.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-fun Inv (Int) Bool)
(declare-fun nu () Bool)
(assert (forall ((tla_hr_next__1 Int))
  (=> (and true (<= 1 tla_hr_next__1) (<= tla_hr_next__1 12))
      (Inv tla_hr_next__1))))
(assert (and nu
     (forall ((hr Int))
       (= (Inv hr)
          (and (<= 1 hr)
               (<= hr 12)
               (Inv hr)
               (=> true (Inv (ite (not (= hr 12)) (+ hr 1) 1))))))))
(set-info :candidates (Inv ((hr Int)) ((<= 1 hr) (<= hr 12))))
(check-sat)
