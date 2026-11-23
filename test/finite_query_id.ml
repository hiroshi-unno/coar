open Core

let per_domain = 5_000

let allocate () =
  List.init per_domain ~f:(fun _ ->
      Preprocessing.Preprocessor.fresh_finite_query_id ())

let () =
  let domains = List.init 4 ~f:(fun _ -> Domain.spawn allocate) in
  let ids = List.concat_map domains ~f:Domain.join in
  let sorted = List.sort ids ~compare:Int.compare in
  let unique = List.dedup_and_sort ids ~compare:Int.compare in
  if List.length ids <> 4 * per_domain then failwith "lost finite-query ids";
  if List.length unique <> List.length ids then
    failwith "duplicate finite-query ids";
  (match sorted with
  | [] -> failwith "no finite-query ids"
  | first :: _ ->
      List.iteri sorted ~f:(fun i id ->
          if id <> first + i then failwith "gap in finite-query ids"));
  printf "3 finite-query id checks, 0 violations\n"
