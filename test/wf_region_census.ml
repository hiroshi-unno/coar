open Core

let per_domain = 5_000

let worker reason () =
  for _ = 1 to per_domain do
    ignore (PCSatCommon.WfRegion.refuse reason : (_, string) Result.t)
  done

let () =
  let domains =
    [
      Domain.spawn (worker "left");
      Domain.spawn (worker "right");
      Domain.spawn (worker "left");
      Domain.spawn (worker "right");
    ]
  in
  List.iter domains ~f:(fun domain -> ignore (Domain.join domain));
  let counts = PCSatCommon.WfRegion.refusal_counts () in
  let count reason =
    Option.value (List.Assoc.find counts reason ~equal:String.equal) ~default:0
  in
  if count "left" <> 2 * per_domain then failwith "lost left refusal counts";
  if count "right" <> 2 * per_domain then failwith "lost right refusal counts";
  printf "2 WF-region census checks, 0 violations\n"
