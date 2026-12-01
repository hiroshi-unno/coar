; The SMT-LIB2 fixpoint format over a datatype: an option is none or some(v).  Inv holds of an option whose value,
; if any, is non-negative, and of none, which it steps to; asked of some(1) it is valid.  Its twin
; smt2_datatype_option_nu_invalid.smt2 asks it of some(-1).
(declare-datatypes ((Opt 0)) (((none) (some (val Int)))))
(declare-fun Inv (Opt) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (Inv (some 1)))
(assert (and nu (forall ((o Opt)) (= (Inv o) (and (=> ((_ is some) o) (>= (val o) 0)) (Inv none))))))
(check-sat)
