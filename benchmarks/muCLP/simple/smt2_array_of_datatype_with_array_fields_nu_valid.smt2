; An invariant over an array of a datatype with two array fields: a function of functions in the TLA+ frontend's
; canonical form (tla_fn1 holds a function's domain and map), counters merged by maximum as in tlaplus/Examples'
; CRDT. Inv says each node's own entry is at least every node's view of it; a max-merge keeps that (valid, by hand).
; Reduced from the frontend's Safety problem for CRDT, while PCSat under muval_tla.json still raised
; Invalid_argument "List.nth_exn -1" in its cell-template step; the default -p muclp configuration does not raise.
(set-logic ALL)
(declare-datatypes ((|tla_fn1| 0)) (((tla_fn1_mk (tla_fn1_dom_val (Array Int Bool)) (tla_fn1_map_val (Array Int Int))))))
(declare-fun Inv ((Array Int Bool) (Array Int Bool) (Array Int |tla_fn1|)) Bool)
(declare-fun nu () Bool)
(assert (forall ((Node (Array Int Bool))) (=> true (=> true (Inv Node Node (lambda ((tla_n__1__5 Int)) (ite (select Node tla_n__1__5) (tla_fn1_mk Node (lambda ((tla_o__2__6 Int)) (ite (select Node tla_o__2__6) 0 0))) (tla_fn1_mk ((as const (Array Int Bool)) false) ((as const (Array Int Int)) 0)))))))))
(assert (and nu (forall ((Node (Array Int Bool)) (counter__dom (Array Int Bool)) (counter__map (Array Int |tla_fn1|))) (= (Inv Node counter__dom counter__map) (=> true (and (forall ((tla_n__9 Int)) (=> true (forall ((tla_o__10 Int)) (=> true (>= (select (tla_fn1_map_val (select counter__map tla_n__9)) tla_n__9) (select (tla_fn1_map_val (select counter__map tla_o__10)) tla_n__9)))))) (forall ((tla_n__4__2 Int) (tla_o__5__3 Int)) (=> true (Inv Node counter__dom (ite (select counter__dom tla_o__5__3) (store counter__map tla_o__5__3 (tla_fn1_mk Node (lambda ((tla_nodeView__7__4 Int)) (ite (select Node tla_nodeView__7__4) (ite (> (select (tla_fn1_map_val (select counter__map tla_n__4__2)) tla_nodeView__7__4) (select (tla_fn1_map_val (select counter__map tla_o__5__3)) tla_nodeView__7__4)) (select (tla_fn1_map_val (select counter__map tla_n__4__2)) tla_nodeView__7__4) (select (tla_fn1_map_val (select counter__map tla_o__5__3)) tla_nodeView__7__4)) 0)))) counter__map))))))))))
(check-sat)
