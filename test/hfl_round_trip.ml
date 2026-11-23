(* Property test of lib/HFL's readers, printers and translations.

   For every HES file (.in, .hfl) under the directories given as arguments
   (by default benchmarks/HFL, whose ocaml/ holds RCaml's OCaml representations,
   from the repository root):
   - it is read in the union dialect, and in each tool dialect that accepts
     it;
   - for every dialect [d] whose printer can express it,
     [parse_d (print_d e)] is [e] up to alpha-renaming (the canonical forms
     the reader produces are fixed points of the round trip);
   - [B (T e)] is [e] up to alpha-renaming, where [T] prints RCaml's OCaml
     representation and [B] reads it back;
   - [dual (dual e)] is [e];
   - an order-1 file becomes a muCLP with one predicate per equation.
   For every OCaml file (.ml) in a Boolean HFL mode, [B] reads it and
   [B (T (B o))] is [B o].
   It prints a count per check and per dialect, the refusals grouped by
   construct, every failure, and ends with DONE; the exit status is 1 when a
   property failed. *)

open Core
open HFL
open HflSyntax

let failures = ref 0
let counts = Hashtbl.create (module String)
let bump k = Hashtbl.update counts k ~f:(function None -> 1 | Some n -> n + 1)

let fail file what =
  incr failures;
  printf "FAIL %s: %s\n" file what

let dialects = [ Rethfl; Hflmc2; Muhfl; Coar ]

let check_hes file (e : hes) =
  bump "read (union)";
  List.iter dialects ~f:(fun d ->
      let dn = string_of_dialect d in
      (match
         HflReader.parse ~dialect:d ~filename:file (In_channel.read_all file)
       with
      | _ -> bump ("read as " ^ dn)
      | exception HflReader.Refused msg ->
          bump ("refused reading as " ^ dn);
          ignore msg);
      match HflPrinter.print ~dialect:d e with
      | exception HflPrinter.Unprintable msg -> bump ("unprintable: " ^ msg)
      | text -> (
          match HflReader.parse ~dialect:d ~filename:file text with
          | e' ->
              if alpha_equal e e' then bump ("print/parse round trip " ^ dn)
              else fail file ("print/parse round trip " ^ dn ^ ":\n" ^ text)
          | exception HflReader.Refused msg ->
              fail file ("printed " ^ dn ^ " text not readable: " ^ msg ^ "\n" ^ text)));
  (let o = HflToOCaml.print e in
   match HflOfOCaml.parse ~filename:file o with
   | e' ->
       if alpha_equal e e' then bump "B (T e) = e"
       else fail file ("B (T e) differs:\n" ^ o)
   | exception HflOfOCaml.Refused msg -> fail file ("B refused T's output: " ^ msg ^ "\n" ^ o));
  if equal_hes (dual_hes (dual_hes e)) e then bump "dual (dual e) = e"
  else fail file "dual (dual e) <> e";
  if is_order1 e then
    match HflToMuCLP.to_problem e with
    | p ->
        if List.length p.MuCLP.Problem.preds = List.length e.eqns then
          bump "order 1: muCLP built, one predicate per equation"
        else fail file "muCLP: predicate count differs"
    | exception exn -> fail file ("muCLP not built: " ^ Exn.to_string exn)

let check_ml file =
  let text = In_channel.read_all file in
  if String.is_substring text ~substring:"\"hfl_prop_as_bool\"" then
    match HflOfOCaml.parse ~filename:file text with
    | e -> (
        bump "B o (OCaml in the Boolean mode)";
        match HflOfOCaml.parse ~filename:file (HflToOCaml.print e) with
        | e' ->
            if alpha_equal e e' then bump "B (T (B o)) = B o"
            else fail file "B (T (B o)) <> B o"
        | exception HflOfOCaml.Refused msg -> fail file ("B (T (B o)): " ^ msg))
    | exception HflOfOCaml.Refused msg -> fail file ("B refused: " ^ msg)

let check_beta_capture () =
  let input =
    App
      ( App
          ( Abs
              ( "x",
                Some TProp,
                Abs ("y", Some TProp, And (Var "x", Var "y_1")) ),
            Var "y" ),
        Bool true )
  in
  match beta input with
  | And (Var "y", Var "y_1") ->
      bump "beta substitution avoids every input name"
  | got ->
      ignore got;
      fail "<beta-capture>"
        "beta reduction captured the free y_1 or reused an input binder"

let check_parallel_dialects () =
  let padding = "/*" ^ String.make 100_000 'x' ^ "*/" in
  let with_exists = "%HES\nX =v ∃ x. x = 0.\n" ^ padding in
  let plain = "%HES\nX =v true.\n" ^ padding in
  let start = Atomic.make false in
  let run text expect_refusal =
    while not (Atomic.get start) do
      Domain.cpu_relax ()
    done;
    List.init 20 ~f:(fun _ ->
        match HflReader.parse ~dialect:Rethfl text with
        | _ -> not expect_refusal
        | exception HflReader.Refused msg ->
            expect_refusal && String.is_substring msg ~substring:"has no exists")
  in
  let a = Domain.spawn (fun () -> run with_exists true) in
  let b = Domain.spawn (fun () -> run plain false) in
  Atomic.set start true;
  let results = Domain.join a @ Domain.join b in
  if List.for_all results ~f:Fn.id then
    bump "parallel HFL readers keep dialect evidence separate"
  else fail "<parallel-dialects>" "concurrent readers mixed dialect evidence"

let rec walk path =
  if Sys_unix.is_directory_exn path then
    List.iter (List.sort ~compare:String.compare (Sys_unix.ls_dir path))
      ~f:(fun f -> walk (Filename.concat path f))
  else
    match snd (Filename.split_extension path) with
    | Some ("in" | "hfl") -> (
        match HflReader.from_file ~dialect:Coar path with
        | e -> check_hes path e
        | exception HflReader.Refused msg ->
            bump "refused reading (union)";
            printf "refused %s: %s\n" path msg)
    | Some "ml" -> check_ml path
    | _ -> ()

let () =
  check_beta_capture ();
  check_parallel_dialects ();
  let args =
    match List.tl_exn (Array.to_list (Sys.get_argv ())) with
    | [] -> [ "benchmarks/HFL" ]
    | args -> args
  in
  List.iter args ~f:walk;
  Hashtbl.to_alist counts
  |> List.sort ~compare:(fun (a, _) (b, _) -> String.compare a b)
  |> List.iter ~f:(fun (k, n) -> printf "%6d  %s\n" n k);
  printf "failures: %d\nDONE\n" !failures;
  if !failures > 0 then exit 1
