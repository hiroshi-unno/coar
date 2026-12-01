; Inserting an integer into the empty list gives a sorted list: the insertion and sortedness
; clauses of recon_ins_sorted_sat.smt2 (Champion, Chiba, Kobayashi and Sato, "ICE-Based
; Refinement Type Discovery for Higher-Order Functional Programs", JAR 2020, section 5.1)
; with the query narrowed to an empty input list.
; With hyperresolution of positive examples on, a decided example of rho_ins whose parameter
; $1 is a list is resolved into a resolvent that already holds another example's $1 of sort
; Int; unless every step resolves a copy renamed apart, the two sort environments disagree at
; $1.  Expected: sat (rho_sorted(l, b) := b = sorted(l), rho_ins(i, l, r) := l = nil => r = cons(i, nil)).
(set-logic HORN)
(declare-datatypes ((Lst 0)) (((cons (head Int) (tail Lst)) (nil))))
(declare-fun rho_ins (Int Lst Lst) Bool)
(assert (forall ((i Int) (lst Lst))
  (=> (= lst nil) (rho_ins i lst (cons i nil)))))
(assert (forall ((i Int) (hd Int) (tl Lst))
  (=> (<= i hd) (rho_ins i (cons hd tl) (cons i (cons hd tl))))))
(assert (forall ((i Int) (hd Int) (tl Lst) (r Lst))
  (=> (and (> i hd) (rho_ins i tl r)) (rho_ins i (cons hd tl) (cons hd r)))))
(declare-fun rho_sorted (Lst Bool) Bool)
(assert (forall ((lst Lst)) (=> (= lst nil) (rho_sorted lst true))))
(assert (forall ((hd Int) (tl Lst)) (=> (= tl nil) (rho_sorted (cons hd tl) true))))
(assert (forall ((hd1 Int) (hd2 Int) (tl Lst))
  (=> (> hd1 hd2) (rho_sorted (cons hd1 (cons hd2 tl)) false))))
(assert (forall ((hd1 Int) (hd2 Int) (tl Lst) (res Bool))
  (=> (and (<= hd1 hd2) (rho_sorted (cons hd2 tl) res))
      (rho_sorted (cons hd1 (cons hd2 tl)) res))))
(assert (forall ((i Int) (lst Lst) (r Lst)) (=> (and (rho_ins i lst r) (= lst nil) (rho_sorted r false)) false)))
(check-sat)
