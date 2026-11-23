(* Compares two directories of hypothesis-space dumps (written by main.exe
   with COAR_HSPACE_DUMP=<dir>, one file per process named
   hspace.<command digest>.<pid>) as SETS: for each command digest present
   in both, the set of blocks (unknown, round, qualifier/term/constant lines)
   with round at most --rounds (default 1) must be the same on both sides.
   The order of blocks, of files and of lines within a block does not matter;
   a block is the sorted set of its lines.

     hspace_dump_compare.exe [--rounds N] [--all-rounds] DIR_A DIR_B
     hspace_dump_compare.exe [--self-test]

   Exit 0 when no paired command differs, 1 otherwise, 2 on a usage error.
   A command dumped on one side only is counted as unpaired and printed, and
   does not fail the comparison by itself (a run cut short before its first
   hypothesis space writes nothing).  --self-test checks the comparison on
   synthetic dumps: a reordering must compare equal, and a dropped
   qualifier, an added term and a changed constant must each be reported. *)

open Core

type block = { pvar : string; round : int; lines : string list (* sorted *) }

let parse_file path =
  let lines = In_channel.read_lines path in
  let rec go acc cur = function
    | [] -> List.rev acc
    | l :: rest -> (
        match cur with
        | None -> (
            match String.split l ~on:' ' with
            | [ "#hspace"; pvar; round ] ->
                go acc (Some (pvar, Int.of_string round, [])) rest
            | _ -> go acc None rest)
        | Some (pvar, round, ls) ->
            if String.equal l "#end" then
              go
                ({ pvar; round; lines = List.sort ~compare:String.compare ls }
                :: acc)
                None rest
            else go acc (Some (pvar, round, l :: ls)) rest)
  in
  (* a block cut off by the end of the file (a run killed mid-write) is
     dropped *)
  go [] None lines

let command_of_file name =
  match String.split name ~on:'.' with
  | "hspace" :: key :: _ -> Some key
  | _ -> None

let block_key b = sprintf "%s %d\n%s" b.pvar b.round (String.concat ~sep:"\n" b.lines)

(* command digest -> set of block keys *)
let load ~rounds dir =
  let tbl = Hashtbl.create (module String) in
  Array.iter (Sys_unix.readdir dir) ~f:(fun name ->
      match command_of_file name with
      | None -> ()
      | Some key ->
          let blocks = parse_file (Filename.concat dir name) in
          let set =
            Hashtbl.find_or_add tbl key ~default:(fun () -> String.Set.empty)
          in
          let set =
            List.fold blocks ~init:set ~f:(fun s b ->
                match rounds with
                | Some n when b.round > n -> s
                | _ -> Set.add s (block_key b))
          in
          Hashtbl.set tbl ~key ~data:set);
  tbl

let first_line s = List.hd_exn (String.split s ~on:'\n')

(* prints up to [limit] differing lines between blocks of one unknown and
   round, for a reader to see what moved *)
let explain ~limit a_only b_only =
  let by_head s = (first_line s, s) in
  let a = List.map (Set.to_list a_only) ~f:by_head in
  let b = List.map (Set.to_list b_only) ~f:by_head in
  List.iter a ~f:(fun (h, sa) ->
      match List.Assoc.find b h ~equal:String.equal with
      | None -> printf "    A only: block %s\n" h
      | Some sb ->
          let la = String.Set.of_list (List.tl_exn (String.split sa ~on:'\n')) in
          let lb = String.Set.of_list (List.tl_exn (String.split sb ~on:'\n')) in
          printf "    block %s:\n" h;
          List.iteri (Set.to_list (Set.diff la lb)) ~f:(fun i l ->
              if i < limit then printf "      - %s\n" l);
          List.iteri (Set.to_list (Set.diff lb la)) ~f:(fun i l ->
              if i < limit then printf "      + %s\n" l));
  List.iter b ~f:(fun (h, _) ->
      if not (List.Assoc.mem a h ~equal:String.equal) then
        printf "    B only: block %s\n" h)

(* returns (paired, differing, unpaired_a, unpaired_b, blocks_a, blocks_b,
   subset); [subset] counts the differing commands whose blocks on one side
   are all among the other's -- the shape a run cut off earlier on one side
   leaves, as against a block present on both sides with different lines *)
let compare_dirs ?(quiet = false) ~rounds dir_a dir_b =
  let a = load ~rounds dir_a and b = load ~rounds dir_b in
  let paired = ref 0 and differing = ref 0 in
  let unpaired_a = ref 0 and unpaired_b = ref 0 in
  let blocks_a = ref 0 and blocks_b = ref 0 and subset = ref 0 in
  Hashtbl.iteri a ~f:(fun ~key ~data:sa ->
      match Hashtbl.find b key with
      | None ->
          incr unpaired_a;
          if not quiet then printf "unpaired (A only): %s\n" key
      | Some sb ->
          incr paired;
          blocks_a := !blocks_a + Set.length sa;
          blocks_b := !blocks_b + Set.length sb;
          if not (Set.equal sa sb) then (
            incr differing;
            let sub = Set.is_subset sa ~of_:sb || Set.is_subset sb ~of_:sa in
            if sub then incr subset;
            if not quiet then (
              printf "DIFF%s %s: %d blocks only in A, %d only in B\n"
                (if sub then " (subset)" else "") key
                (Set.length (Set.diff sa sb))
                (Set.length (Set.diff sb sa));
              explain ~limit:10 (Set.diff sa sb) (Set.diff sb sa))));
  Hashtbl.iter_keys b ~f:(fun key ->
      if not (Hashtbl.mem a key) then (
        incr unpaired_b;
        if not quiet then printf "unpaired (B only): %s\n" key));
  (!paired, !differing, !unpaired_a, !unpaired_b, !blocks_a, !blocks_b, !subset)

let self_test () =
  let dir () = Filename_unix.temp_dir "hspace_cmp" "" in
  let write d name text = Out_channel.write_all (Filename.concat d name) ~data:text in
  let base_blocks =
    [ "#hspace P 1\nP (x:int)\nQ 0 <= x\nQ x <= 10\nT x + 1\nC 10\n#end\n";
      "#hspace R 1\nP (y:int)\nQ y = 0\n#end\n";
      "#hspace P 2\nP (x:int)\nQ 0 <= x\n#end\n" ]
  in
  let base = dir () in
  write base "hspace.k1.100" (String.concat base_blocks);
  write base "hspace.k2.100" "#hspace S 1\nQ z = 1\n#end\n";
  let case name ~expect_diff mutate =
    let d = dir () in
    mutate d;
    let _, differing, _, _, _, _, _ = compare_dirs ~quiet:true ~rounds:(Some 1) base d in
    let ok = Bool.equal (differing > 0) expect_diff in
    printf "%s %s (differing commands: %d)\n" (if ok then "ok  " else "FAIL") name differing;
    ok
  in
  let results =
    [ case "identical copy compares equal" ~expect_diff:false (fun d ->
          write d "hspace.k1.200" (String.concat base_blocks);
          write d "hspace.k2.200" "#hspace S 1\nQ z = 1\n#end\n");
      case "reordered blocks, lines and files compare equal" ~expect_diff:false
        (fun d ->
          write d "hspace.k1.201" (List.nth_exn base_blocks 2);
          write d "hspace.k1.202"
            "#hspace R 1\nP (y:int)\nQ y = 0\n#end\n#hspace P 1\nC 10\nT x + 1\nQ x <= 10\nQ 0 <= x\nP (x:int)\n#end\n";
          write d "hspace.k2.203" "#hspace S 1\nQ z = 1\n#end\n");
      case "a later round differing is outside --rounds 1" ~expect_diff:false
        (fun d ->
          write d "hspace.k1.204"
            (String.concat
               [ List.nth_exn base_blocks 0; List.nth_exn base_blocks 1;
                 "#hspace P 2\nP (x:int)\n#end\n" ]);
          write d "hspace.k2.204" "#hspace S 1\nQ z = 1\n#end\n");
      case "a dropped qualifier is reported" ~expect_diff:true (fun d ->
          write d "hspace.k1.205"
            (String.concat
               [ "#hspace P 1\nP (x:int)\nQ 0 <= x\nT x + 1\nC 10\n#end\n";
                 List.nth_exn base_blocks 1; List.nth_exn base_blocks 2 ]);
          write d "hspace.k2.205" "#hspace S 1\nQ z = 1\n#end\n");
      case "an added term is reported" ~expect_diff:true (fun d ->
          write d "hspace.k1.206"
            (String.concat
               [ "#hspace P 1\nP (x:int)\nQ 0 <= x\nQ x <= 10\nT x + 1\nT x + 2\nC 10\n#end\n";
                 List.nth_exn base_blocks 1; List.nth_exn base_blocks 2 ]);
          write d "hspace.k2.206" "#hspace S 1\nQ z = 1\n#end\n");
      case "a changed constant is reported" ~expect_diff:true (fun d ->
          write d "hspace.k1.207"
            (String.concat
               [ "#hspace P 1\nP (x:int)\nQ 0 <= x\nQ x <= 10\nT x + 1\nC -10\n#end\n";
                 List.nth_exn base_blocks 1; List.nth_exn base_blocks 2 ]);
          write d "hspace.k2.207" "#hspace S 1\nQ z = 1\n#end\n");
      case "a block missing from one process's file is reported" ~expect_diff:true
        (fun d ->
          write d "hspace.k1.208"
            (String.concat [ List.nth_exn base_blocks 0; List.nth_exn base_blocks 2 ]);
          write d "hspace.k2.208" "#hspace S 1\nQ z = 1\n#end\n") ]
  in
  let failed = List.count results ~f:not in
  printf "hspace_dump_compare self-test: %d cases, %d failed DONE\n"
    (List.length results) failed;
  if failed > 0 then exit 1

let () =
  match Array.to_list (Sys.get_argv ()) |> List.tl_exn with
  | [] | [ "--self-test" ] -> self_test ()
  | args -> (
      let rec parse rounds = function
        | "--rounds" :: n :: rest -> parse (Some (Int.of_string n)) rest
        | "--all-rounds" :: rest -> parse None rest
        | [ a; b ] -> Some (rounds, a, b)
        | _ -> None
      in
      match parse (Some 1) args with
      | None ->
          eprintf
            "usage: hspace_dump_compare.exe [--rounds N | --all-rounds] DIR_A DIR_B\n\
            \       hspace_dump_compare.exe [--self-test]\n";
          exit 2
      | Some (rounds, a, b) ->
          let paired, differing, ua, ub, ba, bb, subset =
            compare_dirs ~rounds a b
          in
          printf
            "hspace_dump_compare: paired=%d differing=%d (subset-shaped=%d) \
             unpaired_a=%d unpaired_b=%d blocks_a=%d blocks_b=%d DONE\n"
            paired differing subset ua ub ba bb;
          if differing > 0 then exit 1)
