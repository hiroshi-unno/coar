(* A census of a value's heap graph, for instruments that ask whether a pass
   kept the sharing of its input.

   [count v] walks [v] as the directed acyclic graph it is in memory and
   returns [(phys, distinct)]: [phys] is the number of physically distinct
   blocks reachable from [v], and [distinct] the number of structurally
   distinct ones (blocks whose contents, read recursively, differ).  So
   [phys = distinct] means every two equal subvalues are one block, and
   [phys / distinct] is how many copies an equal subvalue has on average.

   Contract: [v] holds no abstract or out-of-heap block other than strings,
   floats, custom blocks (hashed by their serialisation) and closures (each
   counted as one constant, as the comparators Base's sets and maps carry
   are the same functions on both sides of a comparison).  A cyclic value is
   not supported (it would not terminate).  The walk forces a full major
   collection first, after which every block is in the major heap, and OCaml
   5 moves a major-heap block only in an explicit compaction, so an address
   names one block for the whole walk; the walk itself allocates only in its
   own tables and never compacts.  [distinct] is exact: each block gets the
   number of the first block met with the same tag and the same fields (an
   immediate field compared by value, a block field by its number; a string,
   float or custom block by its contents), so two blocks share a number
   exactly when they are structurally equal; a digest mixed from the fields'
   hashes cannot promise that, and a linear mix of them counted 29 distinct
   blocks in a test formula that has 79.  It costs one table entry per
   reachable block plus one key per distinct block, the key holding the
   block's field numbers. *)

let address (o : Obj.t) : int = (Obj.magic o : int) lsr 1

exception Over_cap

(* the structure of a block, as [count] numbers it *)
type key =
  | Imm of int
  | Str of string
  | Bits of int64
  | Opaque of string
  | Closure
  | Block of int * int array

(* [count ?cap v]: with [cap], the walk stops (raising [Over_cap]) once more
   than [cap] physical blocks are met, so a census of a value that turned
   into a tree of hundreds of millions of blocks does not itself fill the
   memory with its tables *)
let count ?cap (v : 'a) : int * int =
  let root = Obj.repr v in
  Gc.full_major ();
  (* address -> the number of the block's structure; a structure -> its number *)
  let memo : (int, int) Hashtbl.t = Hashtbl.create 1_000_000 in
  let numbers : (key, int) Hashtbl.t = Hashtbl.create 1_000_000 in
  let number k =
    match Hashtbl.find_opt numbers k with
    | Some n -> n
    | None ->
        let n = Hashtbl.length numbers in
        Hashtbl.replace numbers k n;
        n
  in
  (* an immediate field gets a number of its own through [Imm], so a field is
     always one number whatever its kind, and the full integer range fits *)
  (* recursive: OCaml 5 grows the stack on the heap, so a deep spine needs
     only memory *)
  let rec go (o : Obj.t) =
    if Obj.is_int o then number (Imm (Obj.obj o : int))
    else
      let addr = address o in
      match Hashtbl.find_opt memo addr with
      | Some n -> n
      | None ->
          let tag = Obj.tag o in
          let n =
            if tag = Obj.string_tag then number (Str (Obj.obj o : string))
            else if tag = Obj.double_tag then
              number (Bits (Int64.bits_of_float (Obj.obj o : float)))
            else if tag = Obj.double_array_tag || tag = Obj.custom_tag then
              number (Opaque (Marshal.to_string o []))
            else if tag = Obj.closure_tag || tag = Obj.infix_tag then
              number Closure
            else if tag = Obj.forward_tag then go (Obj.field o 0)
            else if tag >= Obj.no_scan_tag then
              failwith (Printf.sprintf "DagCensus.count: a block of tag %d" tag)
            else
              number
                (Block (tag, Array.init (Obj.size o) (fun i -> go (Obj.field o i))))
          in
          Hashtbl.replace memo addr n;
          (match cap with
          | Some c when Hashtbl.length memo > c -> raise Over_cap
          | _ -> ());
          n
  in
  ignore (go root : int);
  (* the numbers of blocks only: an immediate, a closure and the structures of
     forwarded blocks are numbered too, so count the distinct numbers the
     blocks received *)
  let seen = Hashtbl.create (Hashtbl.length memo) in
  Hashtbl.iter (fun _ n -> Hashtbl.replace seen n ()) memo;
  (Hashtbl.length memo, Hashtbl.length seen)

(* The instrument built on [count]: with COAR_SHARE_CENSUS set in the
   environment, [report label v] prints [count v] with the heap size on
   stderr, as one [share-census] line; unset, it does nothing and walks
   nothing.  It decides nothing.  The variable is read once, at start-up,
   and not through a [lazy]: [report] runs in every solver domain, and a
   [lazy] forced by two domains at once raises [Lazy.Undefined]. *)
let enabled = Option.is_some (Sys.getenv_opt "COAR_SHARE_CENSUS")

(* COAR_SHARE_CENSUS_CAP=N: [report] stops a walk past N physical blocks and
   prints phys=>N (distinct unknown) *)
let cap = Option.bind (Sys.getenv_opt "COAR_SHARE_CENSUS_CAP") int_of_string_opt

let report ?(items = -1) label v =
  if enabled then (
    let t0 = Clock.now_s () in
    let phys, distinct =
      try count ?cap v
      with Over_cap -> (Option.value cap ~default:0 + 1, -1)
    in
    let heap = (Gc.quick_stat ()).Gc.heap_words * 8 / 1_000_000 in
    Printf.eprintf
      "[share-census] %s: items=%d phys=%d distinct=%d ratio=%.2f heap_mb=%d \
       census_s=%.1f\n\
       %!"
      label items phys distinct
      (float_of_int phys /. float_of_int (max 1 distinct))
      heap
      (Clock.now_s () -. t0))
