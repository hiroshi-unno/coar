(* The collector's pacing on a large heap.  OCaml's major collector lets the
   heap grow to about [1 + space_overhead / 100] times the live words before
   a cycle completes; at the runtime's default of 120 a process whose live
   data is 7 GB may hold 15 GB.  Once the major heap has grown past a tier's
   size, [space_overhead] is lowered to that tier's value, so less garbage is
   held beside the live data, at the cost of more collector work on large
   heaps only.  The heap is read at the end of each major cycle
   ([Gc.create_alarm]); the tiers only ever lower the setting.

   Default tiers: 40 from 2 GB, 20 from 6 GB.  Measured on an SV-COMP
   memory-safety input whose run grew to the 15 GB limit in its CEGIS
   resolution phase (one run per arm, 400 s): the resident set at the same
   point of the run fell from 15.1 GB to 9.8 GB with 40 from 2 GB.

   A setting above 1000 (a forked copy's) is never lowered.

   COAR_GC_PACE overrides the tiers: "off", or a comma-separated list of
   "<space_overhead>:<heap MB>".

   Contract: it changes when memory is reclaimed, never a value any
   computation returns; it moves the collector's work, and so the timing of
   finalisers, which can move a single run of a solver whose answers are
   drawn but never its soundness. *)

let default_tiers = [ (40, 2000); (20, 6000) ]

let tiers () =
  match Stdlib.Sys.getenv_opt "COAR_GC_PACE" with
  | None | Some "" -> default_tiers
  | Some "off" -> []
  | Some spec ->
      List.filter_map
        (fun item ->
          match String.split_on_char ':' item with
          | [ o; mb ] -> (
              match (int_of_string_opt o, int_of_string_opt mb) with
              | Some o, Some mb when o > 0 && mb > 0 -> Some (o, mb)
              | _ -> None)
          | _ -> None)
        (String.split_on_char ',' spec)

let install () =
  let words_per_mb = 1_000_000 / (Sys.word_size / 8) in
  let tiers =
    List.sort (fun (_, a) (_, b) -> compare a b)
      (List.map (fun (o, mb) -> (o, mb * words_per_mb)) (tiers ()))
  in
  if tiers <> [] then
    ignore
      (Gc.create_alarm (fun () ->
           let heap = (Gc.quick_stat ()).Gc.heap_words in
           let target =
             List.fold_left
               (fun acc (o, words) -> if heap > words then Some o else acc)
               None tiers
           in
           match target with
           (* a setting above 1000 is a forked copy's deliberate relaxation
              (a copy that lives for one question collects as little as it
              can, so as to write few of the pages it shares with its
              parent): left as it is *)
           | Some o
             when o < (Gc.get ()).Gc.space_overhead
                  && (Gc.get ()).Gc.space_overhead <= 1000 ->
               Gc.set { (Gc.get ()) with Gc.space_overhead = o }
           | _ -> ())
        : Gc.alarm)
