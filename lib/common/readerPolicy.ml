open Core

type t = {
  law_reaches_dependents : bool;
  law_dedup_premises : bool;
  onepoint_constructor_binders : bool;
  fold_inlined_selector_reads : bool;
  skolem_body_variables_only : bool;
  pointwise_before_skolem : bool;
  name_quantified_premises : bool;
  premise_witness_disjuncts : bool;
  law_pin_indexed_relations : bool;
}

let equal a b =
  Bool.equal a.law_reaches_dependents b.law_reaches_dependents
  && Bool.equal a.law_dedup_premises b.law_dedup_premises
  && Bool.equal a.onepoint_constructor_binders b.onepoint_constructor_binders
  && Bool.equal a.fold_inlined_selector_reads b.fold_inlined_selector_reads
  && Bool.equal a.skolem_body_variables_only b.skolem_body_variables_only
  && Bool.equal a.pointwise_before_skolem b.pointwise_before_skolem
  && Bool.equal a.name_quantified_premises b.name_quantified_premises
  && Bool.equal a.premise_witness_disjuncts b.premise_witness_disjuncts
  && Bool.equal a.law_pin_indexed_relations b.law_pin_indexed_relations

let current_key : t option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let current () = Domain.DLS.get current_key
let value ~legacy get = Option.value_map (current ()) ~default:legacy ~f:get

let with_policy policy f =
  let saved = current () in
  Exn.protect
    ~finally:(fun () -> Domain.DLS.set current_key saved)
    ~f:(fun () ->
      Domain.DLS.set current_key (Some policy);
      f ())

let with_update update f =
  match current () with
  | None -> f ()
  | Some policy -> with_policy (update policy) f
