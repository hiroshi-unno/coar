(* Do the two walks of the lower-bound relaxation ([PCSP.Parser.lower_bound_relax],
 * switched by [PCSP.Parser.lower_bound_linear_walk]) give the same relaxed
 * problem, and how long does each take?
 *
 * Per input, as the probe reads it: the input is read as given first (which
 * registers its definitions, as the solver's own read does), then read again
 * with the witness-causing unknowns relaxed (two rounds, the probe's default)
 * once with each walk, each in a forked copy of the process so that both start
 * from the same state (fresh-name counters and global environments).  The two
 * relaxed reads must agree on everything the reader returns: the relaxed
 * assertions (the reader's record of the input), the relaxed names, the lower
 * bounds and the fresh-name counters afterwards (marshalled without sharing,
 * so structurally equal values give the same bytes), and the printed problem;
 * one digest of them is compared.
 *
 * With no argument it checks built-in cases: the five inputs of
 * test/lower_bound_relax.ml, each with the unknown named and with the
 * witness-causing selection, at one and two rounds, and generated clauses with
 * a long disjunction of premises (lengths 100, 200, 400), on which it also
 * prints the time of each walk: the old one grew about eight-fold per doubling
 * (1.1, 8.7 and 62.8 s at 250, 500 and 1000 disjuncts), the linear one about
 * two-fold (0.04, 0.08, 0.20 s).
 *
 * With file arguments it prints, per file,
 *   WALK <same|renamed|DIFF:<parts>|err> plain=<s> quadratic=<s> linear=<s> relaxed=<n> <file>
 * (the three read times in seconds; [renamed]: equal once every fresh name is
 * renumbered by its first occurrence; [DIFF] names the differing parts) and a
 * last line "DONE <files> <diffs>".
 * [--single linear|quadratic FILE] makes only that relaxed read, in-process.
 * [--linear-only] skips the quadratic read and prints its time as "-" (for an
 * input on which it does not finish).
 *
 * Build and run from the repository root with
 *   dune build test/lower_bound_walk_equiv.exe && ./_build/default/test/lower_bound_walk_equiv.exe [--linear-only] [FILE...] *)

open Core
open Ast
open Ast.LogicOld

(* [text] with each fresh name [#tvar<n>] replaced by [#v<k>], [k] the order
   of its first occurrence *)
let canon_fresh text =
  let tbl = Hashtbl.create (module String) in
  let buf = Buffer.create (String.length text) in
  let n = String.length text in
  let rec go i =
    if i >= n then ()
    else if i + 5 <= n && String.equal (String.sub text ~pos:i ~len:5) "#tvar"
    then (
      let j = ref (i + 5) in
      while !j < n && Char.is_digit text.[!j] do incr j done;
      let name = String.sub text ~pos:i ~len:(!j - i) in
      let k =
        Hashtbl.find_or_add tbl name ~default:(fun () -> Hashtbl.length tbl)
      in
      Buffer.add_string buf (sprintf "#v%d" k);
      go !j)
    else (
      Buffer.add_char buf text.[i];
      go (i + 1))
  in
  go 0;
  Buffer.contents buf

(* with [COAR_WALK_DUMP=dir], the canonical text of each walk's read is
   written to [dir/linear.txt] or [dir/quadratic.txt], for a diff *)
let dump linear text =
  (match Sys.getenv "COAR_WALK_DUMP" with
  | Some dir ->
      Out_channel.write_all
        (dir ^ if linear then "/linear.txt" else "/quadratic.txt")
        ~data:text
  | None -> ());
  text

(* everything the reader returns for the relaxed read, as one digest: the
   relaxed assertions (the reader's record of the input), the relaxed names,
   the lower bounds and the printed problem, marshalled without sharing (so
   that two structurally equal values give the same bytes however much of
   them is shared), and the fresh-name counters afterwards (the same draws) *)
let digest_of_read ?(print = fun _ -> ()) ?(names = []) ?(auto = true)
    ?(rounds = 2) ~linear file =
  PCSP.Parser.lower_bound_linear_walk := linear;
  let relaxed = ref [] and lower_bounds = ref [] in
  let pcsp =
    PCSP.Parser.from_smt2_file ~print
      ~inline:true ~skolem_pred:true ~lower_bound_names:names
      ~lower_bound_witness_causing:auto ~lower_bound_rounds:rounds ~relaxed
      ~lower_bounds file
  in
  let phis =
    match get_input_record () with InputAsRead phis -> phis | _ -> []
  in
  let counters =
    List.map ~f:Atomic.get
      Ident.
        [
          tvar_count;
          dontcare_count;
          dummy_tvar_count;
          svar_count;
          evar_count;
          rvar_count;
          pvar_count;
          parameter_cout;
          head_arg_count;
        ]
  in
  let marshal v =
    try Stdlib.Marshal.to_string v [ Stdlib.Marshal.No_sharing ]
    with Invalid_argument _ -> "closure"
  in
  let h x = String.prefix (Stdlib.Digest.to_hex (Stdlib.Digest.string x)) 8 in
  (* one short digest per component, so that a difference names its part:
     assertions, names, bounds, counters, printed problem (a component holding
     a closure is compared by its printed form) *)
  let phis_d =
    match marshal phis with
    | "closure" -> h (String.concat ~sep:"\n" (List.map phis ~f:Formula.str_of))
    | b -> h b
  in
  let bounds_d =
    match marshal !lower_bounds with
    | "closure" ->
        h
          (String.concat ~sep:"\n"
             (List.map !lower_bounds ~f:(fun (x, (ps, body)) ->
                  Ident.name_of_tvar x ^ "("
                  ^ String.concat ~sep:","
                      (List.map ps ~f:(fun (y, _) -> Ident.name_of_tvar y))
                  ^ ")=" ^ Formula.str_of body)))
    | b -> h b
  in
  ( String.concat ~sep:":"
      [
        "A" ^ phis_d;
        "N" ^ h (marshal !relaxed);
        "B" ^ bounds_d;
        "C" ^ h (marshal counters);
        "P" ^ h (PCSP.Problem.str_of pcsp);
        (* the printed assertions, bounds and problem with every fresh name
           ([#tvar<n>]) renumbered by its first occurrence: equal when the two
           reads differ by a renaming of fresh names alone *)
        "R"
        ^ h
            (dump linear @@ canon_fresh
               (String.concat ~sep:"\n"
                  (List.map phis ~f:Formula.str_of
                  @ List.map !lower_bounds ~f:(fun (x, (ps, body)) ->
                        Ident.name_of_tvar x ^ "("
                        ^ String.concat ~sep:","
                            (List.map ps ~f:(fun (y, _) -> Ident.name_of_tvar y))
                        ^ ")=" ^ Formula.str_of body)
                  @ [ PCSP.Problem.str_of pcsp ])));
      ],
    List.length !relaxed )

(* [f ()] in a forked copy of this process, its result sent back as a line;
   both walks are run from the same state (the counters and the global
   environments the first read left), which a second read in one process
   would not see *)
let in_child (f : unit -> string) =
  Out_channel.flush stdout;
  let r, w = Core_unix.pipe () in
  match Core_unix.fork () with
  | `In_the_child ->
      Core_unix.close r;
      let s =
        try f ()
        with exn_ -> "ERR " ^ String.tr ~target:'\n' ~replacement:' ' (Exn.to_string exn_)
      in
      let oc = Core_unix.out_channel_of_descr w in
      Out_channel.output_string oc s;
      Out_channel.close oc;
      Core_unix.exit_immediately 0
  | `In_the_parent pid ->
      Core_unix.close w;
      let ic = Core_unix.in_channel_of_descr r in
      let s = In_channel.input_all ic in
      In_channel.close ic;
      ignore (Core_unix.waitpid pid);
      s

let time f =
  let t0 = Core_unix.gettimeofday () in
  let r = f () in
  (r, Core_unix.gettimeofday () -. t0)

(* one relaxed read in a child: [Ok (digest, relaxed count, seconds)] *)
let child_read ?names ?auto ?rounds ~linear file =
  let s =
    in_child (fun () ->
        let (d, n), t =
          time (fun () -> digest_of_read ?names ?auto ?rounds ~linear file)
        in
        sprintf "%s %d %.3f" d n t)
  in
  match String.split s ~on:' ' with
  | [ d; n; t ] when not (String.is_prefix s ~prefix:"ERR") ->
      Ok (d, Int.of_string n, Float.of_string t)
  | _ -> Error s

(* [`Same n] (n relaxed), [`Diff parts] (the differing components' letters), or [`Err], and the three times; the
   quadratic read is skipped (time [None]) with [linear_only] *)
let compare_walks ?names ?auto ?rounds ?(linear_only = false) file =
  let (), t_plain =
    time (fun () ->
        ignore
          (PCSP.Parser.from_smt2_file
             ~print:(fun _ -> ())
             ~inline:true ~skolem_pred:true file))
  in
  let quad =
    if linear_only then None
    else Some (child_read ?names ?auto ?rounds ~linear:false file)
  in
  let lin = child_read ?names ?auto ?rounds ~linear:true file in
  let verdict =
    match (quad, lin) with
    | _, Error e | Some (Error e), _ -> `Err e
    | None, Ok (_, n, _) -> `Same n
    | Some (Ok (d', _, _)), Ok (d, n, _) ->
        if String.equal d' d then `Same n
        else if
          String.equal
            (List.last_exn (String.split d' ~on:':'))
            (List.last_exn (String.split d ~on:':'))
        then `Renamed n
        else
          `Diff
            (String.concat ~sep:","
               (List.filter_map
                  (List.zip_exn (String.split d' ~on:':') (String.split d ~on:':'))
                  ~f:(fun (a, b) ->
                    if String.equal a b then None else Some (String.prefix a 1))))
  in
  let secs = function Some (Ok (_, _, t)) -> Some t | _ -> None in
  (verdict, t_plain, secs quad, secs (Some lin))

let with_file text f =
  let file = Filename_unix.temp_file "lower_bound_walk" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

(* the inputs of test/lower_bound_relax.ml *)
let loop goal =
  sprintf
    {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((a Int)) (=> (= a 0)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 3)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y)))) (inv (+ x 1)))))
%s
(check-sat)
|}
    goal

let cases =
  [
    ("loop_unsat", loop "(assert (forall ((x Int)) (=> (and (inv x) (>= x 3)) false)))");
    ("loop_sat", loop "(assert (forall ((x Int)) (=> (and (inv x) (> x 3)) false)))");
    ( "counter_sat",
      {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((a Int)) (=> (= a 0)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 10) (p x)) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (>= x 5)) false)))
(check-sat)
|} );
    ( "premise_unsat",
      {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun r (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (r 5))
(assert (forall ((a Int)) (=> (r a)
  (forall ((y Int)) (=> (and (<= 0 y) (< y a)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 5)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 5)) (p y)))) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (>= x 5)) false)))
(check-sat)
|} );
    ( "iff",
      {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun q (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (p x))))
(assert (forall ((x Int)) (=> (= (p x) (q x)) (> x 0))))
(check-sat)
|} );
  ]

(* a clause whose premise is a conjunction of [n] atoms of unknowns, each
   assumed beneath a universal so that the witness-causing selection relaxes
   [p], and whose head demands [p]: the walk passes a disjunction of [n + 1]
   disjuncts in negation normal form *)
let long_clause n =
  let buf = Buffer.create (n * 64) in
  Buffer.add_string buf
    "(set-logic HORN)\n(declare-fun p (Int) Bool)\n(declare-fun q (Int Int) Bool)\n";
  Buffer.add_string buf
    "(assert (forall ((x Int)) (=> (forall ((y Int)) (=> (and (<= 0 y) (< y x)) (p y))) (q x 0))))\n";
  Buffer.add_string buf "(assert (forall ((x Int)) (=> (and";
  for i = 1 to n do
    Buffer.add_string buf (sprintf " (q x %d) (> x %d)" i i)
  done;
  Buffer.add_string buf ") (p x))))\n(check-sat)\n";
  Buffer.contents buf

let fmt = function None -> "-" | Some t -> sprintf "%.2f" t

let () =
  let args = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  (* [--single linear|quadratic FILE]: only the relaxed read with that walk,
     in this process and with no read before it, for an input too large to
     read three times in one memory budget; prints its time and digest *)
  (match args with
  | [ "--single"; walk; file ] ->
      (PCSP.Parser.stage_trace := fun l -> eprintf "%s\n%!" l);
      let (d, n), t =
        time (fun () ->
            digest_of_read
              ~linear:(String.equal walk "linear") file)
      in
      printf "SINGLE %s %.2f relaxed=%d %s %s\n" walk t n d file;
      exit 0
  | _ -> ());
  let linear_only = List.mem args "--linear-only" ~equal:String.equal in
  match List.filter args ~f:(fun a -> not (String.equal a "--linear-only")) with
  | _ :: _ as files ->
      let diffs = ref 0 in
      List.iter files ~f:(fun file ->
          match compare_walks ~linear_only file with
          | verdict, t_plain, t_quad, t_lin ->
              let v, n =
                match verdict with
                | `Same n -> ("same", n)
                | `Renamed n -> ("renamed", n)
                | `Diff parts ->
                    incr diffs;
                    ("DIFF:" ^ parts, -1)
                | `Err e -> ("err:" ^ String.prefix e 160, -1)
              in
              printf "WALK %s plain=%.2f quadratic=%s linear=%s relaxed=%d %s\n%!" v
                t_plain (fmt t_quad) (fmt t_lin) n file
          | exception exn_ when not (Common.Timer.is_async exn_) ->
              printf "WALK err %s (%s)\n%!" file
                (String.prefix (Exn.to_string exn_) 200));
      printf "DONE %d %d\n" (List.length files) !diffs;
      exit (if !diffs = 0 then 0 else 1)
  | [] ->
      let ok = ref 0 and bad = ref 0 in
      let check name cond =
        if cond then (
          incr ok;
          printf "ok   %s\n%!" name)
        else (
          incr bad;
          printf "FAIL %s\n%!" name)
      in
      List.iter cases ~f:(fun (name, text) ->
          with_file text @@ fun file ->
          List.iter
            [
              ("named p", Some [ "p" ], Some false);
              ("witness-causing", None, Some true);
            ]
            ~f:(fun (how, names, auto) ->
              List.iter [ 1; 2 ] ~f:(fun rounds ->
                  let verdict, _, _, _ =
                    compare_walks ?names ?auto ~rounds file
                  in
                  check
                    (sprintf "%s, %s, %d round(s): same relaxation" name how
                       rounds)
                    (match verdict with `Same _ -> true | _ -> false))));
      List.iter [ 100; 200; 400 ] ~f:(fun n ->
          with_file (long_clause n) @@ fun file ->
          let verdict, _, t_quad, t_lin = compare_walks file in
          check
            (sprintf "a %d-disjunct clause: same relaxation, p relaxed (quadratic %s s, linear %s s)"
               n (fmt t_quad) (fmt t_lin))
            (match verdict with `Same 1 -> true | _ -> false));
      printf "%d ok, %d failed\n" !ok !bad;
      exit (if !bad = 0 then 0 else 1)
