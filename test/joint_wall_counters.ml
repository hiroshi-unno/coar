open Core

let domains = 4
let per_domain = 5_000

let () =
  let workers =
    List.init domains ~f:(fun _ ->
        Domain.spawn (fun () ->
            Array.init per_domain ~f:(fun _ ->
                MuStrat.JointWall.next_refinement ())))
  in
  let values =
    List.concat_map workers ~f:(fun worker ->
        Array.to_list (Domain.join worker))
  in
  let unique = Int.Set.of_list values in
  let expected = domains * per_domain in
  if List.length values <> expected then
    failwith "a worker lost a refinement id";
  if Set.length unique <> expected then failwith "refinement ids collided";
  let lo = Option.value_exn (Set.min_elt unique) in
  let hi = Option.value_exn (Set.max_elt unique) in
  if hi - lo + 1 <> expected then
    failwith "the refinement-id sequence has a gap";
  printf "3 joint-wall counter checks, 0 violations\n"
