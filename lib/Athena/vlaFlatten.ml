(* A source rewriting before Frama-C: a local two-dimensional array whose
   inner dimension has a variable length, [T a[R][C];], becomes the
   one-dimensional variable-length array
     long long __athena_vla_cols_a = (C); T a[(long long)(R) * __athena_vla_cols_a];
   and each access [a[I][J]] becomes
     a[(long long)(I) * __athena_vla_cols_a + (J)]
   Frama-C's front end refuses a variable length on any dimension but the
   first, and C99 lays a multi-dimensional array out row after row, so an
   access within the array's rows is to the same element.

   What the rewriting keeps of C's meaning, and what it does not:
   - the row length is read once, where the array is declared, as C reads a
     variable-length array's sizes, and the indices are computed in long
     long, so neither [R * C] nor [I * C + J] wraps or overflows where the
     program's own [int] arithmetic would not;
   - an access past the end of a row but inside the array ([J >= C] with
     [I * C + J < R * C]) is undefined in C and an ordinary access after the
     rewriting: such an execution is read as going on.  An access outside
     the whole array is outside it in both.

   A declaration is rewritten only when it is the one declarator of a
   declaration statement in a block, of a scalar element type, written in
   the main file outside any macro, with size expressions free of side
   effects (identifiers, constants, arithmetic and parentheses), and every
   use of the array is an access [a[I][J]] outside any macro whose indices
   hold no other rewritten access; any other array is left to Frama-C.  The
   replacements hold no line break, so every line keeps its number. *)

open Core

(* the main file's text between two byte offsets, end exclusive *)
let slice text ~from ~upto = String.sub text ~pos:from ~len:(upto - from)

(* a field of an object, [`Null] when absent or when the value is no object *)
let member key (json : Yojson.Safe.t) : Yojson.Safe.t =
  match json with
  | `Assoc fields -> (
      match List.Assoc.find fields key ~equal:String.equal with
      | Some v -> v
      | None -> `Null)
  | _ -> `Null

(* A location outside any macro: its byte offset, the offset after its
   token.  Which file it is in is [in_main]'s question. *)
let plain_loc (loc : Yojson.Safe.t) =
  match loc with
  | `Assoc fields
    when List.for_all fields ~f:(fun (k, _) ->
             not
               (List.mem
                  [ "spellingLoc"; "expansionLoc" ]
                  k ~equal:String.equal)) -> (
      match (member "offset" loc, member "tokLen" loc) with
      | `Int o, `Int n -> Some (o, o + n)
      | _ -> None)
  | _ -> None

(* The ids of the nodes whose location and range lie in the file [main].
   clang's JSON names a location's file only where it differs from the
   location printed before it, so the file is followed in the order the
   locations are printed: a node's [loc], its range's [begin] and [end],
   then its children. *)
let in_main ~main ast =
  let current = ref "" and ids = Hash_set.create (module String) in
  let see (loc : Yojson.Safe.t) =
    let rec go (l : Yojson.Safe.t) =
      (match member "spellingLoc" l with `Assoc _ as x -> go x | _ -> ());
      (match member "expansionLoc" l with `Assoc _ as x -> go x | _ -> ());
      match member "file" l with `String f -> current := f | _ -> ()
    in
    (match loc with `Assoc _ -> go loc | _ -> ());
    String.equal !current main
  in
  let rec walk (node : Yojson.Safe.t) =
    let a = see (member "loc" node) in
    let r = member "range" node in
    let b = see (member "begin" r) in
    let e = see (member "end" r) in
    (match member "id" node with
    | `String i when a && b && e -> Hash_set.add ids i
    | _ -> ());
    match member "inner" node with `List l -> List.iter l ~f:walk | _ -> ()
  in
  walk ast;
  ids

(* the half-open byte range of a node, when it lies in the main file outside
   any macro *)
let plain_range ids node =
  let r = member "range" node in
  match
    (member "id" node, plain_loc (member "begin" r), plain_loc (member "end" r))
  with
  | `String i, Some (b, _), Some (_, e) when b <= e && Hash_set.mem ids i ->
      Some (b, e)
  | _ -> None

let kind node = match member "kind" node with `String k -> k | _ -> ""
let inner node = match member "inner" node with `List l -> l | _ -> []
let id node = match member "id" node with `String s -> s | _ -> ""

let referenced node =
  match member "referencedDecl" node with `Assoc _ as d -> id d | _ -> ""

(* [T[R][C]] with a scalar element type: the element type's text *)
let element_type qual =
  match String.lsplit2 qual ~on:'[' with
  | Some (elem, _)
    when String.for_all elem ~f:(fun c -> Char.is_alpha c || Char.equal c ' ')
         && not (String.is_empty (String.strip elem)) ->
      Some (String.strip elem)
  | _ -> None

(* clang's type [T[R][C]] has a variable-length inner dimension: clang
   writes a constant dimension as its value (a macro or a constant
   expression already folded), a variable one as its expression *)
let variable_inner qual =
  match String.split qual ~on:'[' with
  | [ _; _; c ] -> (
      match String.chop_suffix (String.strip c) ~suffix:"]" with
      | Some c -> not (String.for_all (String.strip c) ~f:Char.is_digit)
      | None -> false)
  | _ -> false

(* [s] is a size expression without side effects *)
let pure_size s =
  (not (String.is_substring s ~substring:"++"))
  && (not (String.is_substring s ~substring:"--"))
  && String.for_all s ~f:(fun c ->
      Char.is_alphanum c || String.mem " _+-*/%()" c)
  && not (String.is_empty (String.strip s))

(* The text after the name in a declarator [name[R][C]]: the two bracketed
   size expressions, when the text is exactly that *)
let two_sizes rest =
  let n = String.length rest in
  let rec close i depth =
    if i >= n then None
    else
      match rest.[i] with
      | '[' -> close (i + 1) (depth + 1)
      | ']' when depth = 0 -> Some i
      | ']' -> close (i + 1) (depth - 1)
      | _ -> close (i + 1) depth
  in
  let rec skip i =
    if i < n && Char.is_whitespace rest.[i] then skip (i + 1) else i
  in
  let i0 = skip 0 in
  if i0 >= n || not (Char.equal rest.[i0] '[') then None
  else
    match close (i0 + 1) 0 with
    | None -> None
    | Some e0 -> (
        let i1 = skip (e0 + 1) in
        if i1 >= n || not (Char.equal rest.[i1] '[') then None
        else
          match close (i1 + 1) 0 with
          | Some e1 when skip (e1 + 1) = n ->
              Some
                ( String.sub rest ~pos:(i0 + 1) ~len:(e0 - i0 - 1),
                  String.sub rest ~pos:(i1 + 1) ~len:(e1 - i1 - 1) )
          | _ -> None)

type candidate = {
  decl_id : string;
  name : string;
  elem : string;
  rows : string;
  cols : string;
  decl_range : int * int;
}

(* the arrays of the main file the rewriting may apply to, and every
   reference to a declaration with its parents, innermost first *)
let collect ids text ast =
  let candidates = ref [] and refs = ref [] in
  let rec walk parents node =
    (match kind node with
    | "VarDecl" -> (
        match (parents, member "name" node, member "type" node) with
        | decl_stmt :: block :: _, `String name, (`Assoc _ as ty) -> (
            let qual =
              match member "qualType" ty with `String q -> q | _ -> ""
            in
            match (element_type qual, plain_range ids node) with
            | Some elem, Some (b, e)
              when String.equal (kind decl_stmt) "DeclStmt"
                   && List.length (inner decl_stmt) = 1
                   && String.equal (kind block) "CompoundStmt" -> (
                let decl_text = slice text ~from:b ~upto:e in
                match String.substr_index decl_text ~pattern:name with
                | Some at -> (
                    let rest =
                      String.drop_prefix decl_text (at + String.length name)
                    in
                    match two_sizes rest with
                    | Some (rows, cols)
                      when pure_size rows && pure_size cols
                           && variable_inner qual ->
                        candidates :=
                          {
                            decl_id = id node;
                            name;
                            elem;
                            rows = String.strip rows;
                            cols = String.strip cols;
                            decl_range = (b, e);
                          }
                          :: !candidates
                    | _ -> ())
                | None -> ())
            | _ -> ())
        | _ -> ())
    | "DeclRefExpr" -> refs := (referenced node, node, parents) :: !refs
    | _ -> ());
    List.iter (inner node) ~f:(walk (node :: parents))
  in
  walk [] ast;
  (!candidates, !refs)

(* the access [a[I][J]] a reference to [a] is the base of: the outer
   subscript's range and those of I and J *)
let access_of ids node parents =
  (* the base reaches the inner subscript through implicit casts *)
  let rec up node = function
    | p :: rest when String.equal (kind p) "ImplicitCastExpr" -> up p rest
    | p :: rest -> Some (node, p, rest)
    | [] -> None
  in
  match up node parents with
  | Some (base, inner_sub, rest)
    when String.equal (kind inner_sub) "ArraySubscriptExpr" -> (
      match inner inner_sub with
      | [ b; i ] when phys_equal b base -> (
          match up inner_sub rest with
          | Some (row, outer_sub, _)
            when String.equal (kind outer_sub) "ArraySubscriptExpr" -> (
              match inner outer_sub with
              | [ r; j ] when phys_equal r row -> (
                  match
                    ( plain_range ids outer_sub,
                      plain_range ids i,
                      plain_range ids j )
                  with
                  | Some o, Some ir, Some jr -> Some (o, ir, jr)
                  | _ -> None)
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

let cols_var c = "__athena_vla_cols_" ^ c.name

(* [text] rewritten, with the names of the arrays flattened; [None] when no
   array qualifies *)
let rewrite_text text ast ~ids =
  let candidates, refs = collect ids text ast in
  let plans =
    List.filter_map candidates ~f:(fun c ->
        let uses =
          List.filter refs ~f:(fun (d, _, _) -> String.equal d c.decl_id)
        in
        let accesses =
          List.map uses ~f:(fun (_, node, parents) ->
              access_of ids node parents)
        in
        if List.for_all accesses ~f:Option.is_some then
          Some (c, List.filter_map accesses ~f:Fn.id)
        else None)
  in
  (* the ranges every edit replaces; overlapping ones (an access inside
     another's index) leave the whole program alone *)
  let edits =
    List.concat_map plans ~f:(fun (c, accesses) ->
        let v = cols_var c in
        ( c.decl_range,
          sprintf "long long %s = (%s); %s %s[(long long)(%s) * %s]" v c.cols
            c.elem c.name c.rows v )
        :: List.map accesses ~f:(fun ((ob, oe), (ib, ie), (jb, je)) ->
            ( (ob, oe),
              sprintf "%s[(long long)(%s) * %s + (%s)]" c.name
                (slice text ~from:ib ~upto:ie)
                v
                (slice text ~from:jb ~upto:je) )))
    |> List.sort ~compare:(fun ((a, _), _) ((b, _), _) -> Int.compare a b)
  in
  let rec disjoint = function
    | ((_, e), _) :: (((b, _), _) :: _ as rest) -> e <= b && disjoint rest
    | _ -> true
  in
  if List.is_empty plans || not (disjoint edits) then None
  else
    let buf = Buffer.create (String.length text + 256) in
    let last =
      List.fold edits ~init:0 ~f:(fun pos ((b, e), repl) ->
          Buffer.add_string buf (slice text ~from:pos ~upto:b);
          Buffer.add_string buf repl;
          e)
    in
    Buffer.add_string buf (slice text ~from:last ~upto:(String.length text));
    Some (Buffer.contents buf, List.map plans ~f:(fun (c, _) -> c.name))

type outcome =
  | Flattened of string list  (** the arrays rewritten *)
  | Unchanged
      (** no array qualifies, or a header is included by a relative name *)
  | Unreadable of string
      (** clang could not read the program; the reason, from clang's first error
          line when it printed one *)

(* clang 16 and later make three things errors by default that C89 allowed
   and GCC still accepts with a warning: a call of an undeclared function, a
   declaration with no type (implicit [int]), and an [int] used as a pointer.
   Benchmark programs often call [__VERIFIER_nondet_int] with no declaration,
   and Frama-C reads such a program; so the pass reads them as warnings
   ([-w] then silences them) rather than leaving the program unread. *)
let lenient_flags =
  [
    "-Wno-error=implicit-function-declaration";
    "-Wno-error=implicit-int";
    "-Wno-error=int-conversion";
  ]

(* clang's first line that reports an error, without its file prefix *)
let first_error text =
  String.split_lines text
  |> List.find_map ~f:(fun line ->
      match String.substr_index line ~pattern:"error: " with
      | Some i -> Some (String.drop_prefix line i)
      | None -> None)

(* The program [src] with its qualifying arrays flattened, written to
   [dir/out] (a name relative to [dir]): [Flattened names] when it rewrote
   any, [Unchanged] when no array qualifies or the program includes a header
   by a relative name (which the copy in [dir] would not find), and
   [Unreadable reason] when clang could not read it, so that the caller can
   say why a variable-length array was left for Frama-C, which refuses one
   on an inner dimension.  [clang args] reads the program as the later steps
   do, with [lenient_flags] added. *)
let run ~clang ~args ~dir ~src ~out =
  let text = In_channel.read_all src in
  if
    (not (String.is_substring text ~substring:"["))
    || String.is_substring text ~substring:"#include \""
  then Unchanged
  else
    let ast_file = Filename.concat dir (out ^ ".ast.json") in
    let err_file = Filename.concat dir (out ^ ".ast.err") in
    let remove file =
      try Core_unix.unlink file with Core_unix.Unix_error _ -> ()
    in
    (* [spawn_session] does not search PATH *)
    let clang =
      if String.mem clang '/' then clang
      else
        Option.value ~default:clang
          (List.find_map
             (String.split ~on:':'
                (Option.value ~default:"" (Sys.getenv "PATH")))
             ~f:(fun d ->
               let p = Filename.concat d clang in
               if Sys_unix.file_exists_exn p then Some p else None))
    in
    let pid =
      Process.spawn_session clang
        ([ "-fsyntax-only"; "-w" ] @ lenient_flags
        @ [ "-Xclang"; "-ast-dump=json" ]
        @ args @ [ src ])
        ~stdout:ast_file ~stderr:err_file
    in
    let status = Process.wait pid in
    let errors = try In_channel.read_all err_file with Sys_error _ -> "" in
    remove err_file;
    match status with
    | Caml_unix.WEXITED 0 -> (
        let ast =
          try Ok (Yojson.Safe.from_file ast_file)
          with Yojson.Json_error m | Sys_error m -> Error m
        in
        remove ast_file;
        match ast with
        | Error m -> Unreadable ("clang's syntax tree could not be read: " ^ m)
        | Ok ast -> (
            match rewrite_text text ast ~ids:(in_main ~main:src ast) with
            | Some (rewritten, names) ->
                Out_channel.write_all (Filename.concat dir out) ~data:rewritten;
                Flattened names
            | None -> Unchanged))
    | status ->
        remove ast_file;
        Unreadable
          (match first_error errors with
          | Some e -> e
          | None -> (
              match status with
              | Caml_unix.WEXITED n ->
                  Printf.sprintf "clang exited with status %d" n
              | Caml_unix.WSIGNALED n ->
                  Printf.sprintf "clang was killed by signal %d" n
              | Caml_unix.WSTOPPED n ->
                  Printf.sprintf "clang was stopped by signal %d" n))
