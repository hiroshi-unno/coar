(* Replays one decomposition question offline: reads polynomials written by
   [Cad.Poly.to_string] (one per line, variables x0, x1, ...), and builds
   the decomposition of R^nvars adapted to them with [Cad.Decomp.make],
   printing the time and the number of cells.  Usage:
     cad_replay.exe NVARS FILE [MAX_CELLS]
   With REPLAY_DOWN="d0;d1;..." (one polynomial per variable, in the
   printer's syntax over the new variables), every input polynomial is first
   rewritten by x_i := d_i (all at once), so the same question can be timed
   in other coordinates.
     cad_replay.exe read NVARS FILE [lower]
   reads instead a formula written by [Cad.Formula.to_string] (the dump's
   "formula:" line, that prefix allowed) and times the stochastic Horn
   reading [read_tau_linear ~nd:NVARS] of it (the supremum, or with [lower]
   the infimum), under REPLAY_COVERING=decomposition|relevant|cells|signs (default
   relevant, with the size threshold of the solver) and, with
   REPLAY_PARTIAL=1, the partial decomposition, REPLAY_PAIRS=1 the two-form
   coordinates, REPLAY_INCR=1 the incremental session of the sample coverings; it prints the pieces, the
   cells built and the time.  With DECOMP_TRACE set, the decomposition prints its basis sizes level by
   level as it goes.  Lines that are empty or start with '#' are skipped. *)

open Cad

(* A reader for [Poly.to_string]'s output: terms joined by " + ", each a
   coefficient (a rational or a parenthesised polynomial of lower level)
   optionally followed by "*x<v>[^<k>]", or a bare "x<v>[^<k>]". *)
let parse s =
  let n = String.length s in
  let pos = ref 0 in
  let peek () = if !pos < n then Some s.[!pos] else None in
  let skip_ws () = while !pos < n && s.[!pos] = ' ' do incr pos done in
  let int_ () =
    let st = !pos in
    while !pos < n && s.[!pos] >= '0' && s.[!pos] <= '9' do incr pos done;
    int_of_string (String.sub s st (!pos - st))
  in
  let var_pow () =
    (* at 'x' *)
    incr pos;
    let v = int_ () in
    let k = if peek () = Some '^' then (incr pos; int_ ()) else 1 in
    Poly.var_pow v k
  in
  let rec poly () =
    let t = term () in
    skip_ws ();
    if !pos + 1 < n && s.[!pos] = '+' then (
      incr pos;
      skip_ws ();
      Poly.add t (poly ()))
    else t
  and term () =
    skip_ws ();
    match peek () with
    | Some 'x' -> var_pow ()
    | Some '(' ->
        incr pos;
        let c = poly () in
        if peek () <> Some ')' then failwith "parse: ')' expected";
        incr pos;
        mono c
    | _ ->
        let st = !pos in
        if peek () = Some '-' then incr pos;
        while
          !pos < n
          && (match s.[!pos] with '0' .. '9' | '/' -> true | _ -> false)
        do
          incr pos
        done;
        mono (Poly.const (Q.of_string (String.sub s st (!pos - st))))
  and mono c =
    if peek () = Some '*' then (
      incr pos;
      Poly.mul c (var_pow ()))
    else c
  in
  let p = poly () in
  skip_ws ();
  if !pos <> n then failwith (Printf.sprintf "parse: trailing text at %d" !pos);
  p

(* [compose env p]: [p] with every variable [v] replaced by [env v], all at
   once. *)
let rec compose env p =
  match p with
  | Poly.C _ -> p
  | Poly.P (v, cs) ->
      let x = env v in
      Array.fold_right
        (fun c acc -> Poly.add (compose env c) (Poly.mul x acc))
        cs Poly.zero

(* A reader for [Formula.to_string]'s output: "true", "false", "~f",
   parenthesised lists joined by " /\\ " or " \\/ ", and atoms
   "<polynomial> <rel> 0".  A '(' opens a polynomial's coefficient rather
   than a list when its matching ')' is followed by '*'. *)
let parse_formula s =
  let n = String.length s in
  let pos = ref 0 in
  let starts lit =
    !pos + String.length lit <= n && String.sub s !pos (String.length lit) = lit
  in
  let expect lit =
    if starts lit then pos := !pos + String.length lit
    else failwith (Printf.sprintf "parse_formula: %S expected at %d" lit !pos)
  in
  let matching i =
    let d = ref 0 and j = ref i in
    (try
       while true do
         (match s.[!j] with
         | '(' -> incr d
         | ')' ->
             decr d;
             if !d = 0 then raise Exit
         | _ -> ());
         incr j
       done
     with Exit -> ());
    !j
  in
  let rec formula () =
    if starts "true" then (expect "true"; Formula.True)
    else if starts "false" then (expect "false"; Formula.False)
    else if starts "~" then (expect "~"; Formula.Not (formula ()))
    else if starts "(" && not (let j = matching !pos in j + 1 < n && s.[j + 1] = '*')
    then (
      expect "(";
      let first = formula () in
      let items = ref [ first ] and conn = ref None in
      let rec loop () =
        if starts " /\\ " then (expect " /\\ "; conn := Some `And; items := formula () :: !items; loop ())
        else if starts " \\/ " then (expect " \\/ "; conn := Some `Or; items := formula () :: !items; loop ())
      in
      loop ();
      expect ")";
      match !conn with
      | None -> first
      | Some `And -> Formula.And (List.rev !items)
      | Some `Or -> Formula.Or (List.rev !items))
    else
      let st = !pos in
      while !pos < n && not (String.contains "<=>" s.[!pos]) do incr pos done;
      let p = parse (String.trim (String.sub s st (!pos - st))) in
      let rel =
        List.find
          (fun r -> starts (Formula.str_of_rel r ^ " 0"))
          Formula.[ Le; Lt; Ne; Ge; Gt; Eq ]
      in
      expect (Formula.str_of_rel rel ^ " 0");
      Formula.Atom (p, rel)
  in
  let f = formula () in
  if !pos <> n then failwith (Printf.sprintf "parse_formula: trailing text at %d" !pos);
  f

let read_mode () =
  let nd = int_of_string Sys.argv.(2) in
  let ic = open_in Sys.argv.(3) in
  let text = String.trim (really_input_string ic (in_channel_length ic)) in
  let text =
    let pre = "formula: " in
    if String.length text >= String.length pre
       && String.sub text 0 (String.length pre) = pre
    then String.sub text (String.length pre) (String.length text - String.length pre)
    else text
  in
  let phi = parse_formula text in
  if Formula.to_string phi <> text then failwith "parse_formula: round trip differs";
  let upper = not (Array.length Sys.argv > 4 && Sys.argv.(4) = "lower") in
  let module H = MuCyc.StochasticHornSearch in
  (match Sys.getenv_opt "REPLAY_COVERING" with
  | Some "decomposition" -> H.domain_covering () := `Decomposition
  | Some "cells" -> H.domain_covering () := `Cells
  | Some "signs" -> H.domain_covering () := `Signs
  | _ -> H.domain_covering () := `Relevant);
  H.reading_coords_pairs () := Sys.getenv_opt "REPLAY_PAIRS" = Some "1";
  H.cover_incremental () := Sys.getenv_opt "REPLAY_INCR" = Some "1";
  H.partial_cells () := Sys.getenv_opt "REPLAY_PARTIAL" = Some "1";
  Printf.printf "formula of %d chars, %d polynomials, %d domain variables, partial %b\n%!"
    (String.length text) (List.length (Formula.polys phi)) nd !(H.partial_cells ());
  let t0 = Unix.gettimeofday () in
  match H.read_tau_linear ~upper ~nd phi with
  | None -> Printf.printf "declined\nDONE\n%!"
  | Some pw ->
      let st = Stats.get () in
      Printf.printf "%d pieces, %d cells built, %.2f s, top heap %d MB\n%!"
        (List.length pw) st.Stats.decomp_cells
        (Unix.gettimeofday () -. t0)
        ((Gc.quick_stat ()).Gc.top_heap_words * 8 / 1_000_000);
      if Sys.getenv_opt "REPLAY_PRINT" <> None then
        List.iter
          (fun (f, (r : H.rat)) ->
            Printf.printf "  %s -> (%s)/(%s)\n" (Formula.to_string f)
              (Poly.to_string r.num) (Poly.to_string r.den))
          pw;
      print_endline "DONE"

(* cad_replay.exe cover NVARS NKEEP FILE: times the strongest interpolant's
   covering of a formula written by [Formula.to_string] (the cover dump's
   "formula:" line), with REPLAY_PAIRS=1 in the two-form coordinates; with
   REPLAY_CHECK=1 checks the covering against the formula at the sample points
   of a decomposition adapted to both (when NKEEP = NVARS). *)
let cover_mode () =
  let nvars = int_of_string Sys.argv.(2) and nkeep = int_of_string Sys.argv.(3) in
  let ic = open_in Sys.argv.(4) in
  let text = String.trim (really_input_string ic (in_channel_length ic)) in
  let text =
    let pre = "formula: " in
    if String.length text >= String.length pre
       && String.sub text 0 (String.length pre) = pre
    then String.sub text (String.length pre) (String.length text - String.length pre)
    else text
  in
  let phi = parse_formula text in
  if Formula.to_string phi <> text then failwith "parse_formula: round trip differs";
  let module H = MuCyc.StochasticHornSearch in
  H.cover_coords_pairs () := Sys.getenv_opt "REPLAY_PAIRS" = Some "1";
  H.cover_coords_pairs_skip_base () := Sys.getenv_opt "REPLAY_SKIP_BASE" = Some "1";
  H.cover_by_models () := Sys.getenv_opt "REPLAY_MODELS" = Some "1";
  H.cover_incremental () := Sys.getenv_opt "REPLAY_INCR" = Some "1";
  Printf.printf "formula of %d chars, %d polynomials, %d vars, %d kept, pairs %b\n%!"
    (String.length text) (List.length (Formula.polys phi)) nvars nkeep
    !(H.cover_coords_pairs ());
  let chosen = (* global-ok: local to one call *) ref None in
  (if !(H.cover_coords_pairs ()) then
     let t = Unix.gettimeofday () in
     let k =
       Decomp.pair_coords ~skip_base:!(H.cover_coords_pairs_skip_base ()) nvars
         (Formula.polys phi)
     in
     chosen := k;
     Printf.printf "choice of coordinates: %s, %.2f s\n%!"
       (match k with None -> "none" | Some k -> Poly.to_string k.Decomp.up.(0) ^ ", " ^ Poly.to_string k.Decomp.up.(1))
       (Unix.gettimeofday () -. t));
  let t0 = Unix.gettimeofday () in
  let chi = H.cover ~nvars ~nkeep phi in
  let st = Stats.get () in
  Printf.printf "covering of %d chars, %d decomps, %d cells built, %.2f s, top heap %d MB\n%!"
    (String.length (Formula.to_string chi)) st.Stats.decomps st.Stats.decomp_cells
    (Unix.gettimeofday () -. t0)
    ((Gc.quick_stat ()).Gc.top_heap_words * 8 / 1_000_000);
  Printf.printf "incremental checks: %d answered, %d passed to the fresh query\n%!"
    (Atomic.get NraSat.incr_answered) (Atomic.get NraSat.incr_fallback);
  (* REPLAY_CHECK=z3: phi xor chi asked of Z3 (nlsat), whose Unsat is the
     equivalence and whose Sat model is re-checked exactly before it is
     reported as a point where the two differ *)
  if Sys.getenv_opt "REPLAY_CHECK" = Some "z3" && nkeep = nvars then (
    let t = Unix.gettimeofday () in
    let xor =
      Formula.or_ [ Formula.and_ [ phi; Formula.not_ chi ]; Formula.and_ [ chi; Formula.not_ phi ] ]
    in
    let r =
      match NraSat.sat ~nvars xor with
      | NraSat.Unsat -> "equivalent (Z3 unsat of phi xor chi)"
      | NraSat.Sat m ->
          "DIFFER at " ^ String.concat ", " (Array.to_list (Array.map Ran.to_string m))
      | exception NraSat.Unknown r -> "unknown: " ^ r
    in
    Printf.printf "check by Z3: %s, %.2f s\n%!" r (Unix.gettimeofday () -. t));
  if Sys.getenv_opt "REPLAY_CHECK" = Some "1" && nkeep = nvars then (
    (* in the chosen coordinates when there are some, where the
       decomposition is the cheap one: phi xor chi holds at x iff it holds
       for phi (D z) and chi (D z) at z = U x *)
    let phi, chi =
      match !chosen with
      | None -> (phi, chi)
      | Some k ->
          let n = Array.length k.Decomp.down in
          let d w = if w < n then k.Decomp.down.(w) else Poly.var w in
          (H.subst_formula d phi, H.subst_formula d chi)
    in
    let _, cells =
      Decomp.of_formula nvars
        (Formula.or_ [ Formula.and_ [ phi; Formula.not_ chi ]; Formula.and_ [ chi; Formula.not_ phi ] ])
    in
    Printf.printf "check: %d cells where the covering and the formula differ\n%!"
      (List.length cells));
  print_endline "DONE"

let () =
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "read" then (read_mode (); exit 0);
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "cover" then (cover_mode (); exit 0);
  let nvars = int_of_string Sys.argv.(1) in
  let ic = open_in Sys.argv.(2) in
  let max_cells =
    if Array.length Sys.argv > 3 then Some (int_of_string Sys.argv.(3)) else None
  in
  let polys = ref [] in
  (try
     while true do
       let l = String.trim (input_line ic) in
       if l <> "" && l.[0] <> '#' then polys := parse l :: !polys
     done
   with End_of_file -> ());
  let polys = List.rev !polys in
  let polys =
    match Sys.getenv_opt "REPLAY_DOWN" with
    | None -> polys
    | Some d ->
        let down = Array.of_list (List.map parse (String.split_on_char ';' d)) in
        List.map (compose (fun v -> down.(v))) polys
  in
  (* the reader is checked against the printer on every input line *)
  List.iter
    (fun p ->
      if not (Poly.equal (parse (Poly.to_string p)) p) then
        failwith "parse: round trip differs")
    polys;
  Printf.printf "%d polynomials, %d variables\n%!" (List.length polys) nvars;
  let t0 = Unix.gettimeofday () in
  let cad = Decomp.make ?max_cells nvars polys in
  Printf.printf "basis %s\ncells %d leaves, %.2f s\nDONE\n%!"
    (String.concat " | "
       (Array.to_list
          (Array.mapi (fun v l -> Printf.sprintf "L%d %d" v (List.length l)) cad.Decomp.basis)))
    (List.length (Decomp.leaves cad))
    (Unix.gettimeofday () -. t0)
