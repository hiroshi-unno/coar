open Core

let fail name =
  eprintf "FAILED: %s\n%!" name;
  exit 1

let check name cond =
  if not cond then fail name;
  printf "ok: %s\n%!" name

let () =
  let domains = 4 in
  let draws_per_domain = 10_000 in
  let counter = Atomic.make 0 in
  let draw () =
    Array.init draws_per_domain ~f:(fun _ ->
        Classification.TB_Classifier.fresh_key counter)
  in
  let workers =
    Array.init (domains - 1) ~f:(fun _ -> Domain.spawn draw)
  in
  let all =
    Array.to_list (draw ())
    @ List.concat_map (Array.to_list workers) ~f:(fun worker ->
          Array.to_list (Domain.join worker))
  in
  let expected = domains * draws_per_domain in
  let keys = String.Set.of_list all in
  check "all concurrent draws returned" (List.length all = expected);
  check "concurrent keys are distinct" (Set.length keys = expected);
  check "the sequence is exact and gap-free"
    (List.for_all (List.range 1 (expected + 1)) ~f:(fun i ->
         Set.mem keys (sprintf "#S_%d" i)));
  printf "tb_classifier_keys: 3 ok, 0 violations\n%!"
