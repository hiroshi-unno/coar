(* A cooperative teacher for the integer part of a counterexample.

   A counterexample query may be answered by any of its models, and a solver
   returns the cheapest: on a loop whose bound S is only constrained by
   [1 <= S], every counterexample has S = 1 or 2.  Then every bound of the
   form [kS - 1] or [kS - i - 1] (k = 2..5) takes one of a handful of values
   at the examples, a cell bound [j <= 5i] is indistinguishable from
   [j <= 5S - 1], and literals about the examples' own constants ([S <= 1],
   [i = 0]) are free in every disjunct that covers them: the version space
   holds the intended invariant and countless cubes the data cannot tell
   apart from it.

   This asks the query a second time with a preference added: the integer
   variables of the first model, taken together, must be at Manhattan
   distance at least [m] from those of the counterexample last returned for
   the same set of variables.  The distance [m] adapts as in the cooperative
   verifiers of Batz, Chen, Junges, Kaminski, Katoen and Matheja,
   "Probabilistic Program Verification via Inductive Synthesis of Inductive
   Invariants" (TACAS 2023, Definition 5 and its implementation): doubled
   when a distant model is found, halved (never below 1) when it is not.

   Contract: [reask] returns either [model] unchanged or a model the [ask]
   callback returned for [phi] conjoined with the distance condition, so
   whatever it returns is a model of [phi] whenever [ask] answers models of
   the formula it is given -- a counterexample all the same.  It only chooses
   WHICH counterexample is used, so it cannot change a verdict.  No integer
   variable in the model, or a model whose integers already lie at distance
   [m] or more, asks nothing.  A [t] belongs to one validator: its state (last
   point and current [m] per set of variable names) grows by one entry per
   distinct set and is not shared by independent solves.

   With [~reals:true] the real variables of the model count too: the point
   is the integer and real variables together, the distance is taken over
   the rationals and the condition is stated over the reals (an integer
   variable through [to_real]).  That mode keeps its state apart from the
   integer mode's.  Without it (the default) only the integers count, as
   above.  On a counterexample query over real-valued states (the relaxed
   states of a quantitative bound problem) a linear solver answers with a
   vertex next to the last one, so the counterexamples can creep one unit
   along one ray per round while the synthesizer adjusts one slope; asking
   for a doubling distance reaches far along the ray in a logarithmic number
   of rounds. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

type model = ((Ident.tvar * Sort.t) * Term.t option) list

(* the integer variables the model gives a numeral to, sorted by name *)
let int_point (model : model) : (Ident.tvar * Z.t) list =
  List.sort ~compare:(fun (x, _) (y, _) -> Ident.tvar_compare x y)
  @@ List.filter_map model ~f:(fun ((x, s), t) ->
      match (s, t) with
      | T_int.SInt, Some t -> (
          match Term.value_of (Evaluator.simplify_term t) with
          | Value.Int z -> Some (x, z)
          | _ -> None
          | exception exn when not (Common.Timer.is_async exn) -> None)
      | _ -> None)

let key_of point =
  String.concat ~sep:","
    (List.map point ~f:(fun (x, _) -> Ident.name_of_tvar x))

let distance p q =
  List.fold2_exn p q ~init:Z.zero ~f:(fun acc (_, a) (_, b) ->
      Z.add acc (Z.abs (Z.sub a b)))

(* [sum_x |x - last_x| >= m] over the variables of [last], quantifier-free
   and linear *)
let distance_condition ~(last : (Ident.tvar * Z.t) list) ~(m : Z.t) =
  let abs_diff (x, c) =
    let v = Term.mk_var x T_int.SInt and c = T_int.mk_int c in
    T_bool.ifte (Formula.geq v c) (T_int.mk_sub v c) (T_int.mk_sub c v)
  in
  Formula.geq
    (T_int.mk_sum (T_int.zero ()) (List.map last ~f:abs_diff))
    (T_int.mk_int m)

type t = {
  state : (string, (Ident.tvar * Z.t) list * Z.t) Hashtbl.t;
  state_q : (string, (Ident.tvar * Sort.t * Q.t) list * Q.t) Hashtbl.t;
  lock : Stdlib.Mutex.t;
  asked : int ref;
  moved : int ref;
}

let create () =
  {
    state = Hashtbl.create (module String);
    state_q = Hashtbl.create (module String);
    lock = Stdlib.Mutex.create ();
    asked = ref 0;
    moved = ref 0;
  }

let initial_m = Z.of_int 4

let reset t =
  Stdlib.Mutex.protect t.lock (fun () ->
      Hashtbl.clear t.state;
      Hashtbl.clear t.state_q;
      t.asked := 0;
      t.moved := 0)

let stats t = Stdlib.Mutex.protect t.lock (fun () -> (!(t.asked), !(t.moved)))

let int_measure t key =
  Stdlib.Mutex.protect t.lock (fun () ->
      Option.map (Hashtbl.find t.state key) ~f:snd)

(* the integer and real variables the model gives a numeral to, sorted by
   name, with their sorts *)
let num_point (model : model) : (Ident.tvar * Sort.t * Q.t) list =
  List.sort ~compare:(fun (x, _, _) (y, _, _) -> Ident.tvar_compare x y)
  @@ List.filter_map model ~f:(fun ((x, s), t) ->
      match (s, t) with
      | (T_int.SInt | T_real.SReal), Some t -> (
          match Term.value_of (Evaluator.simplify_term t) with
          | Value.Int z -> Some (x, s, Q.of_bigint z)
          | Value.Real q -> Some (x, s, q)
          | _ -> None
          | exception exn when not (Common.Timer.is_async exn) -> None)
      | _ -> None)

let key_of_q point =
  String.concat ~sep:","
    (List.map point ~f:(fun (x, _, _) -> Ident.name_of_tvar x))

let distance_q p q =
  List.fold2_exn p q ~init:Q.zero ~f:(fun acc (_, _, a) (_, _, b) ->
      Q.add acc (Q.abs (Q.sub a b)))

(* [sum_x |x - last_x| >= m] over the variables of [last], over the reals,
   quantifier-free and linear *)
let distance_condition_q ~(last : (Ident.tvar * Sort.t * Q.t) list) ~(m : Q.t) =
  let abs_diff (x, s, c) =
    let v =
      let v = Term.mk_var x s in
      match s with T_int.SInt -> T_irb.mk_int_to_real v | _ -> v
    in
    let c = T_real.mk_real c in
    T_bool.ifte (Formula.geq v c) (T_real.mk_rsub v c) (T_real.mk_rsub c v)
  in
  Formula.geq
    (T_real.mk_rsum (T_real.rzero ()) (List.map last ~f:abs_diff))
    (T_real.mk_real m)

let reask_q t ~(ask : Formula.t -> model option) (phi : Formula.t)
    (model : model) : model =
  let point = num_point model in
  if List.is_empty point then model
  else
    let key = key_of_q point in
    let two = Q.of_int 2 in
    match Hashtbl.find t.state_q key with
    | None ->
        Hashtbl.set t.state_q ~key ~data:(point, Q.of_bigint initial_m);
        model
    | Some (last, m) ->
        if Q.geq (distance_q point last) m then (
          Hashtbl.set t.state_q ~key ~data:(point, m);
          model)
        else (
          incr t.asked;
          match ask (Formula.mk_and phi (distance_condition_q ~last ~m)) with
          | Some model' when String.equal (key_of_q (num_point model')) key ->
              incr t.moved;
              Hashtbl.set t.state_q ~key ~data:(num_point model', Q.mul m two);
              model'
          | Some model' ->
              (* a model naming other variables is still a model of [phi];
                 keep the measure *)
              incr t.moved;
              Hashtbl.set t.state_q ~key ~data:(point, Q.mul m two);
              model'
          | None ->
              Hashtbl.set t.state_q ~key ~data:(point, Q.max Q.one (Q.div m two));
              model)

let reask_unlocked t ?(reals = false) ~(ask : Formula.t -> model option)
    (phi : Formula.t) (model : model) : model =
  if reals then reask_q t ~ask phi model
  else
    let point = int_point model in
    if List.is_empty point then model
    else
      let key = key_of point in
      match Hashtbl.find t.state key with
      | None ->
          Hashtbl.set t.state ~key ~data:(point, initial_m);
          model
      | Some (last, m) ->
          if Z.geq (distance point last) m then (
            Hashtbl.set t.state ~key ~data:(point, m);
            model)
          else (
            incr t.asked;
            match ask (Formula.mk_and phi (distance_condition ~last ~m)) with
            | Some model' when String.equal (key_of (int_point model')) key ->
                incr t.moved;
                Hashtbl.set t.state ~key
                  ~data:(int_point model', Z.mul m (Z.of_int 2));
                model'
            | Some model' ->
                (* a model naming other variables (one the solver completed
                   differently) is still a model of [phi]; keep the measure *)
                incr t.moved;
                Hashtbl.set t.state ~key ~data:(point, Z.mul m (Z.of_int 2));
                model'
            | None ->
                Hashtbl.set t.state ~key
                  ~data:(point, Z.max Z.one (Z.div m (Z.of_int 2)));
                model)

let reask t ?(reals = false) ~ask phi model =
  Stdlib.Mutex.protect t.lock (fun () -> reask_unlocked t ~reals ~ask phi model)
