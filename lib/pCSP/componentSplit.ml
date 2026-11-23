(* Splitting an SMT-LIB constraint file into parts over disjoint unknowns.

   Two unknowns are connected when one top-level form (an assertion, or a
   definition) mentions both, directly or through the body of a definition it
   mentions.  The file's problem is then the conjunction of the problems of its
   connected components, each over unknowns of its own:

     exists P1 P2. forall u. (C1(P1, u) /\ C2(P2, u))
       iff  (exists P1. forall u. C1(P1, u)) /\ (exists P2. forall u. C2(P2, u))

   because the universal quantifier distributes over the conjunction and the two
   existential choices are independent; with dependency sets (a
   [declare-dep-exists-fun]) each unknown's choice still depends only on the
   universals of its own set, and with interpretation-dependent terms the
   choice made for each model of the theory splits the same way.  So the file
   is satisfiable iff every part is, unsatisfiable iff some part is, and a
   solution of the file is the union of the parts' solutions.

   The split is textual: each part is the input with the declarations,
   definitions and assertions of the other parts left out, every other form
   kept verbatim and in order, so a part is read exactly as the same forms in
   the whole file would be (a solver that re-reads its input under other
   switches reads the part).  Which symbols link is decided conservatively:
   every symbol a [declare-fun], [declare-const], [declare-var], [declare-rel],
   [declare-dep-exists-fun], [declare-fnp], [declare-totp], [declare-uniqp]
   or [declare-wfp] introduces links the forms that mention it, whether it is
   an unknown or not; only sorts, datatypes and the universally quantified
   [declare-forall-fun] and [declare-forall-sort] are shared by every part.
   Too much linking only gives fewer parts.  A file that uses a command whose
   effect is not a set of forms ([push], [pop], [check-sat-assuming],
   [check-sat-using], [define-funs-rec], or more than one [check-sat]) is not
   split. *)
open Core

type sexp = Atom of string | List of sexp list

(* the top-level forms of [text], each with its parsed tree and its exact text;
   comments between forms are dropped, everything inside a form is kept.
   [None] when the text is not a sequence of balanced forms. *)
let forms_of_text text =
  let n = String.length text in
  let i = ref 0 in
  let error = ref false in
  let rec skip_ws () =
    if !i < n then
      match text.[!i] with
      | ' ' | '\t' | '\n' | '\r' ->
          incr i;
          skip_ws ()
      | ';' ->
          while !i < n && Char.(text.[!i] <> '\n') do
            incr i
          done;
          skip_ws ()
      | _ -> ()
  in
  let atom () =
    let start = !i in
    (match text.[!i] with
    | '"' ->
        incr i;
        let fin = ref false in
        while (not !fin) && !i < n do
          if Char.(text.[!i] = '"') then
            if !i + 1 < n && Char.(text.[!i + 1] = '"') then i := !i + 2
            else (
              incr i;
              fin := true)
          else incr i
        done;
        if not !fin then error := true
    | '|' ->
        incr i;
        while !i < n && Char.(text.[!i] <> '|') do
          incr i
        done;
        if !i < n then incr i else error := true
    | _ ->
        while
          !i < n
          &&
          match text.[!i] with
          | ' ' | '\t' | '\n' | '\r' | '(' | ')' | ';' | '"' -> false
          | _ -> true
        do
          incr i
        done);
    Atom (String.sub text ~pos:start ~len:(!i - start))
  in
  let rec sexp () =
    skip_ws ();
    if !i >= n then (
      error := true;
      Atom "")
    else
      match text.[!i] with
      | '(' ->
          incr i;
          let items = ref [] in
          let rec loop () =
            skip_ws ();
            if !i >= n then error := true
            else if Char.(text.[!i] = ')') then incr i
            else (
              items := sexp () :: !items;
              if not !error then loop ())
          in
          loop ();
          List (List.rev !items)
      | ')' ->
          error := true;
          incr i;
          Atom ""
      | _ -> atom ()
  in
  let rec top acc =
    skip_ws ();
    if !error then None
    else if !i >= n then Some (List.rev acc)
    else
      let start = !i in
      let s = sexp () in
      if !error then None
      else top ((s, String.sub text ~pos:start ~len:(!i - start)) :: acc)
  in
  top []

let rec atoms = function
  | Atom a -> [ a ]
  | List l -> List.concat_map l ~f:atoms

(* the symbol a linking declaration introduces *)
let declared = function
  | List
      (Atom
         ( "declare-fun" | "declare-const" | "declare-var" | "declare-rel"
         | "declare-dep-exists-fun" | "declare-fnp" | "declare-wfp" )
      :: Atom name
      :: _) ->
      Some name
  | List (Atom ("declare-totp" | "declare-uniqp") :: _ :: Atom name :: _) ->
      Some name
  | _ -> None

(* the name a definition introduces *)
let defined = function
  | List
      (Atom ("define-fun" | "define-fun-rec" | "define-const") :: Atom name :: _)
    ->
      Some name
  | _ -> None

let unsplittable = function
  | List
      (Atom
         ( "push" | "pop" | "check-sat-assuming" | "check-sat-using"
         | "define-funs-rec" )
      :: _) ->
      true
  | _ -> false

(* forms every part keeps: sorts, datatypes, universals, options and the
   closing commands *)
let shared = function
  | List
      (Atom
         ( "declare-sort" | "define-sort" | "declare-datatype"
         | "declare-datatypes" | "declare-codatatypes" | "declare-forall-fun"
         | "declare-forall-sort" | "set-logic" | "set-option" | "check-sat"
         | "exit" | "get-model" )
      :: _) ->
      true
  | _ -> false

(** [split text] is [Some parts] when the SMT-LIB [text] has two or more parts
    over disjoint linking symbols (see the header), each part the text of an
    input of its own, the parts ordered by their number of linking symbols,
    fewest first; [None] when it has one part or cannot be split. Assertions
    that mention no linking symbol go with the part of most symbols. A linking
    symbol no form mentions is declared in that part too. *)
let split text =
  match forms_of_text text with
  | None -> None
  | Some forms ->
      let sexps = List.map forms ~f:fst in
      if
        List.exists sexps ~f:unsplittable
        || List.count sexps ~f:(function
             | List (Atom "check-sat" :: _) -> true
             | _ -> false)
           > 1
      then None
      else
        let linking =
          String.Hash_set.of_list (List.filter_map sexps ~f:declared)
        in
        (* each definition's linking symbols, closed through the definitions
           its body mentions (in file order, so a definition sees the
           closures of the ones before it) *)
        let defs = String.Table.create () in
        let symbols_of s =
          List.fold (atoms s) ~init:String.Set.empty ~f:(fun acc a ->
              if Hash_set.mem linking a then Set.add acc a
              else
                match Hashtbl.find defs a with
                | Some syms -> Set.union acc syms
                | None -> acc)
        in
        List.iter sexps ~f:(fun s ->
            match defined s with
            | Some name ->
                let body =
                  match s with
                  | List (_ :: _ :: rest) -> List rest
                  | _ -> List []
                in
                Hashtbl.set defs ~key:name ~data:(symbols_of body)
            | None -> ());
        (* union-find over the linking symbols *)
        let parent = String.Table.create () in
        let rec find x =
          match Hashtbl.find parent x with
          | None -> x
          | Some p when String.equal p x -> x
          | Some p ->
              let r = find p in
              Hashtbl.set parent ~key:x ~data:r;
              r
        in
        let union a b =
          let ra = find a and rb = find b in
          if not (String.equal ra rb) then Hashtbl.set parent ~key:ra ~data:rb
        in
        (* the forms that link: everything but declarations of linking
           symbols and the shared forms *)
        let form_symbols =
          List.map sexps ~f:(fun s ->
              if Option.is_some (declared s) || shared s then String.Set.empty
              else
                match defined s with
                | Some name -> Hashtbl.find_exn defs name
                | None -> symbols_of s)
        in
        List.iter form_symbols ~f:(fun syms ->
            match Set.to_list syms with
            | [] -> ()
            | x :: rest -> List.iter rest ~f:(union x));
        (* the parts are the classes of the symbols some form mentions; a
           declared symbol no form mentions joins the last part *)
        let used = String.Set.union_list form_symbols in
        let roots =
          Set.fold used ~init:String.Map.empty ~f:(fun acc x ->
              Map.add_multi acc ~key:(find x) ~data:x)
        in
        if Map.length roots < 2 then None
        else
          let parts =
            List.sort (Map.to_alist roots) ~compare:(fun (_, a) (_, b) ->
                Int.compare (List.length a) (List.length b))
          in
          let index = String.Table.create () in
          List.iteri parts ~f:(fun k (r, _) -> Hashtbl.set index ~key:r ~data:k);
          let last = List.length parts - 1 in
          let part_of_symbols syms =
            match Set.min_elt syms with
            | Some x -> Hashtbl.find_exn index (find x)
            | None -> last
          in
          let buffers =
            Array.init (List.length parts) ~f:(fun _ -> Buffer.create 4096)
          in
          let emit k text =
            Buffer.add_string buffers.(k) text;
            Buffer.add_char buffers.(k) '\n'
          in
          List.iter2_exn forms form_symbols ~f:(fun (s, text) syms ->
              match declared s with
              | Some name ->
                  emit
                    (Option.value ~default:last
                       (Hashtbl.find index (find name)))
                    text
              | None ->
                  if shared s then
                    Array.iteri buffers ~f:(fun k _ -> emit k text)
                  else if Option.is_some (defined s) && Set.is_empty syms then
                    Array.iteri buffers ~f:(fun k _ -> emit k text)
                  else emit (part_of_symbols syms) text);
          Some (Array.to_list (Array.map buffers ~f:Buffer.contents))
