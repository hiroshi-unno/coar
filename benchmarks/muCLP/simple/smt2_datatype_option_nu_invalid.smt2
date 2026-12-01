; The SMT-LIB2 fixpoint format over a datatype: Inv asked of some(-1), whose value is negative, is invalid.  Its
; twin smt2_datatype_option_nu_valid.smt2 asks it of some(1).
(declare-datatypes ((Opt 0)) (((none) (some (val Int)))))
(declare-fun Inv (Opt) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (Inv (some (- 1))))
(assert (and nu (forall ((o Opt)) (= (Inv o) (and (=> ((_ is some) o) (>= (val o) 0)) (Inv none))))))
(check-sat)
