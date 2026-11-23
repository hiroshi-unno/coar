open Core

let domains = 4
let per_domain = 5_000

let () =
  let workers =
    List.init domains ~f:(fun _ ->
        Domain.spawn (fun () ->
            Array.init per_domain ~f:(fun _ ->
                Interpolation.QueryDump.next_index ())))
  in
  let values =
    List.concat_map workers ~f:(fun worker ->
        Array.to_list (Domain.join worker))
  in
  let unique = Int.Set.of_list values in
  let expected = domains * per_domain in
  if List.length values <> expected then failwith "a worker lost an index";
  if Set.length unique <> expected then
    failwith "concurrent dump indices collided";
  if
    (not (Option.equal Int.equal (Set.min_elt unique) (Some 1)))
    || not (Option.equal Int.equal (Set.max_elt unique) (Some expected))
  then failwith "the dump-index sequence has a gap";
  printf "3 query-dump counter checks, 0 violations\n"
