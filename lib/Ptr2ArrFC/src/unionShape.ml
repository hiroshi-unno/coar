(* The shapes of the unions UnionFold leaves, which decide how each is
   represented.  A union read and written through members of different types
   is outside the fragment; every one of them has a representation by bytes
   (a byte region's), and two cheaper representations exist for the unions
   that do not need it:

   - uniform: every scalar an accessed member holds has one type, at a
     position that is a multiple of its size.  Writing through one member
     and reading through another then reads a cell at the type it was
     written, so the union is an array of that type (UnionCells);
   - bits: the union is 1, 2, 4 or 8 bytes of integers, bit-fields, floats
     and doubles, no address inside it is taken and its array members are
     subscripted by constants.  It is then one unsigned integer, its bytes
     least significant first, and every member a division and a remainder
     by powers of two (UnionBits);
   - bytes: anything else without a long double.  The transformation keeps
     an object whose type contains such a union in a byte region.

   The scalars a member holds are its leaves: the type opened at structure
   fields and array elements, each leaf with its bit position in the union's
   layout.  A nested union contributes the leaves of its own accessed
   members.  The accessed members of a union are those some offset in the
   program names (a member never named is only ever copied with the whole
   union).

   The translation shortens a pointer to an index, so the layout of a member
   that holds pointers changes.  A union to be kept in bytes is pointer-clean
   when each of its pointer leaves overlaps only pointer leaves at the same
   position and of the same size, and no other leaf lies after a pointer
   leaf inside a member that another member's leaves overlap there: then
   members overlap after the translation as they did before it, and no
   execution reads an index as an integer.  A union that is not is refused
   (reading a pointer's bytes as an integer observes an address). *)

open Cil_types

type kind = Int | Float | Pointer | Long_double | Bitfield

(* A leaf: [lo] and [width] in bits from the union's start; [path] the
   offset that reaches it from the member (constant subscripts). *)
type leaf = { lo : int; width : int; kind : kind; ltype : typ; path : offset }

type shape =
  | Uniform of typ * int  (** the cell type and the number of cells *)
  | Bits of int  (** the size in bytes *)
  | Bytes
  | Refused of string

type info = {
  comp : compinfo;
  size : int;  (** bytes *)
  align : int;
  accessed : fieldinfo list;
  whole : bool;  (** a value of the union's type is copied, passed or returned *)
  inner_addr : bool;  (** the address of a member, or of something inside one, is taken *)
  var_index : bool;  (** a member's array is subscripted by a non-constant *)
  nested_whole : bool;
      (** something inside a member that itself contains a union is read or
          written whole *)
  shape : shape;
  not_uniform : string;  (** why it is not uniform ("" when it is) *)
  not_bits : string;  (** why it is not bits ("" when it is, or when uniform) *)
}

exception Too_many_leaves

let leaf_limit = 4096
let norm = TypeNorm.normal

let is_union t = match Ast_types.unroll_node t with TComp ci -> not ci.cstruct | _ -> false

let union_of t = match Ast_types.unroll_node t with TComp ci when not ci.cstruct -> Some ci | _ -> None

(* The unions of the program that are not the pthread library's. *)
let unions file =
  let opaque = Pthread.opaque_comps file in
  List.filter_map
    (function
      | GCompTag (ci, _) when (not ci.cstruct) && not (Hashtbl.mem opaque ci.ckey) -> Some ci
      | _ -> None)
    file.globals

(* What the program does with each union: (accessed members, whole, inner
   address, variable subscript), by union key. *)
type uses = {
  mutable u_accessed : fieldinfo list;
  mutable u_whole : bool;
  mutable u_inner_addr : bool;
  mutable u_var_index : bool;
  mutable u_nested_whole : bool;
}

let no_uses () =
  { u_accessed = []; u_whole = false; u_inner_addr = false; u_var_index = false; u_nested_whole = false }

let rec contains_union seen t =
  match Ast_types.unroll_node t with
  | TArray (t', _) -> contains_union seen t'
  | TComp ci ->
      (not ci.cstruct)
      || (not (Hashtbl.mem seen ci.ckey))
         && begin
              Hashtbl.add seen ci.ckey ();
              List.exists (fun fi -> contains_union seen fi.ftype) (Option.value ~default:[] ci.cfields)
            end
  | _ -> false

let collect_uses file =
  let tbl : (int, uses) Hashtbl.t = Hashtbl.create 16 in
  let get ci =
    match Hashtbl.find_opt tbl ci.ckey with
    | Some u -> u
    | None ->
        let u = no_uses () in
        Hashtbl.replace tbl ci.ckey u;
        u
  in
  let rec constant_path = function
    | NoOffset -> true
    | Field (_, o) -> constant_path o
    | Index (e, o) -> Cil.isIntegerConstant (Cil.constFold true e) && constant_path o
  in
  let rec walk ~addr = function
    | NoOffset -> ()
    | Index (_, o) -> walk ~addr o
    | Field (fi, o) ->
        if not fi.fcomp.cstruct then begin
          let u = get fi.fcomp in
          if not (List.memq fi u.u_accessed) then u.u_accessed <- u.u_accessed @ [ fi ];
          if addr then u.u_inner_addr <- true;
          if not (constant_path o) then u.u_var_index <- true;
          if (not addr) && contains_union (Hashtbl.create 4) (Cil.typeOffset fi.ftype o) then
            u.u_nested_whole <- true
        end;
        walk ~addr o
  in
  let whole t = Option.iter (fun ci -> (get ci).u_whole <- true) (union_of t) in
  let rec fun_types seen t =
    match Ast_types.unroll_node t with
    | TFun (r, args, _) ->
        whole r;
        Option.iter (List.iter (fun (_, t, _) -> whole t)) args
    | TPtr t' | TArray (t', _) -> fun_types seen t'
    | TComp ci when not (Hashtbl.mem seen ci.ckey) ->
        Hashtbl.add seen ci.ckey ();
        Option.iter (List.iter (fun fi -> fun_types seen fi.ftype)) ci.cfields
    | _ -> ()
  in
  let vis =
    object
      inherit Visitor.frama_c_inplace

      method! vlval (_, off) = walk ~addr:false off; Cil.DoChildren

      method! vinitoffs o = walk ~addr:false o; Cil.DoChildren

      method! vexpr e =
        (match e.enode with
         | AddrOf (_, off) | StartOf (_, off) -> walk ~addr:true off
         | _ -> ());
        whole (Cil.typeOf e);
        Cil.DoChildren

      method! vinst i =
        (match i with
         | Call (Some lv, _, _, _) -> whole (Cil.typeOfLval lv)
         | Local_init (v, ConsInit _, _) -> whole v.vtype
         | _ -> ());
        Cil.DoChildren

      method! vvdec v = fun_types (Hashtbl.create 4) v.vtype; Cil.DoChildren
    end
  in
  Visitor.visitFramacFileSameGlobals vis file;
  fun ci ->
    match Hashtbl.find_opt tbl ci.ckey with
    | Some u -> u
    | None -> no_uses ()

(* The length of an array type's dimension; none for one without a length
   (a flexible array member), which holds nothing of its own. *)
let len_of_array len = try Cil.lenOfArray64 len with Cil.LenOfArray _ -> Z.zero

let bits t = Cil.bitsSizeOf t
let bytes t = Cil.bitsSizeOf t / 8

let rec append_offset o tail =
  match o with
  | NoOffset -> tail
  | Field (f, o') -> Field (f, append_offset o' tail)
  | Index (e, o') -> Index (e, append_offset o' tail)

(* The leaves of type [t] at bit [base], reached by [path]; [accessed] gives
   the accessed members of a nested union. *)
let leaves ~accessed t =
  let count = ref 0 in
  let acc = ref [] in
  let add l =
    incr count;
    if !count > leaf_limit then raise Too_many_leaves;
    acc := l :: !acc
  in
  let rec go base path t =
    let here o = append_offset path o in
    match Ast_types.unroll_node t with
    | TInt _ | TEnum _ ->
        let kind = if Fragment.is_fnid t then Pointer else Int in
        add { lo = base; width = bits t; kind; ltype = t; path }
    | TFloat FLongDouble -> add { lo = base; width = bits t; kind = Long_double; ltype = t; path }
    | TFloat _ -> add { lo = base; width = bits t; kind = Float; ltype = t; path }
    | TPtr _ -> add { lo = base; width = bits t; kind = Pointer; ltype = t; path }
    | TArray (elt, _) ->
        let n = Z.to_int (len_of_array (match Ast_types.unroll_node t with TArray (_, l) -> l | _ -> None)) in
        let w = bits elt in
        if n > leaf_limit then raise Too_many_leaves;
        for i = 0 to n - 1 do
          go (base + (i * w)) (here (Index (Cil.integer ~loc:Fileloc.unknown i, NoOffset))) elt
        done
    | TComp ci ->
        let fields = Option.value ~default:[] ci.cfields in
        let fields = if ci.cstruct then fields else List.filter (fun fi -> List.memq fi (accessed ci)) fields in
        List.iter
          (fun fi ->
            if fi.fname <> "" || fi.fbitfield = None then begin
              let off, width = Cil.fieldBitsOffset fi in
              match fi.fbitfield with
              | Some _ ->
                  if width > 0 then
                    add
                      { lo = base + off;
                        width;
                        kind = Bitfield;
                        ltype = fi.ftype;
                        path = here (Field (fi, NoOffset)) }
              | None -> go (base + off) (here (Field (fi, NoOffset))) fi.ftype
            end)
          fields
    | TVoid | TFun _ | TNamed _ | TBuiltin_va_list -> ()
  in
  fun base path ->
    acc := [];
    count := 0;
    go base path t;
    List.rev !acc

(* The one scalar type every leaf of [t] has, all at multiples of its size
   with nothing between them, or the reason there is none. *)
let uniform_type ~accessed t =
  let exception No of string in
  let same a b =
    match (a, b) with
    | None, x | x, None -> x
    | Some a, Some b ->
        if Ast_types.is_ptr a && Ast_types.is_ptr b && not (Ast_types.is_fun_ptr a || Ast_types.is_fun_ptr b)
        then Some a
        else if Cil_datatype.Typ.equal (norm a) (norm b) then Some a
        else raise (No "scalars of different types")
  in
  let rec go t =
    match Ast_types.unroll_node t with
    | TInt _ | TEnum _ | TFloat _ | TPtr _ ->
        if (match Ast_types.unroll_node t with TFloat FLongDouble -> true | _ -> false) then
          raise (No "a long double");
        Some t
    | TArray (elt, _) -> go elt
    | TComp ci ->
        if ci.cattr <> [] then raise (No "an attribute on a member's type");
        let fields = Option.value ~default:[] ci.cfields in
        let fields = if ci.cstruct then fields else List.filter (fun fi -> List.memq fi (accessed ci)) fields in
        if fields = [] then raise (No "a member with no scalar accessed");
        let r =
          List.fold_left
            (fun r fi ->
              if fi.fbitfield <> None then raise (No "a bit-field");
              if fi.falignas <> None then raise (No "an _Alignas member");
              same r (go fi.ftype))
            None fields
        in
        (* no padding: a structure's fields fill it *)
        if ci.cstruct && List.fold_left (fun s fi -> s + bits fi.ftype) 0 fields <> bits t then
          raise (No "padding inside a member");
        r
    | TVoid | TFun _ | TNamed _ | TBuiltin_va_list -> raise (No "a member that is not data")
  in
  match go t with Some t -> Ok t | None -> Error "no scalar" | exception No why -> Error why

let type_has_pointer t =
  let seen = Hashtbl.create 4 in
  let rec go t =
    match Ast_types.unroll_node t with
    | TPtr _ -> true
    | TInt _ | TEnum _ -> Fragment.is_fnid t
    | TArray (t', _) -> go t'
    | TComp ci ->
        (not (Hashtbl.mem seen ci.ckey))
        && begin
             Hashtbl.add seen ci.ckey ();
             List.exists (fun fi -> go fi.ftype) (Option.value ~default:[] ci.cfields)
           end
    | _ -> false
  in
  go t

let unsigned_of_bytes n =
  List.find_opt
    (fun t -> bytes t = n)
    [ Cil_const.ucharType; Cil_const.ushortType; Cil_const.uintType; Cil_const.ulongLongType ]

(* Pointer-cleanness of a union kept in bytes, from the leaves of its
   accessed members (one list per member): a pointer leaf overlaps only
   pointer leaves that coincide with it, and a leaf that lies after a
   pointer leaf of its member (so that shortening the pointer moves it)
   overlaps only leaves that coincide with it in members whose leaves before
   that position are the same (so that they move alike). *)
let pointer_clean (members : leaf list list) =
  let overlap a b = a.lo < b.lo + b.width && b.lo < a.lo + a.width in
  let coincide a b = a.lo = b.lo && a.width = b.width && a.kind = b.kind in
  let before pos m = List.filter (fun l -> l.lo < pos) m in
  let after_pointer l m = List.exists (fun p -> p.kind = Pointer && p.lo < l.lo) m in
  let same_prefix pos m m' =
    let a = before pos m and b = before pos m' in
    List.length a = List.length b && List.for_all2 coincide a b
  in
  List.for_all
    (fun m ->
      List.for_all
        (fun l ->
          List.for_all
            (fun m' ->
              m' == m
              || List.for_all
                   (fun o ->
                     (not (overlap l o))
                     ||
                     if l.kind = Pointer || o.kind = Pointer then coincide l o && same_prefix l.lo m m'
                     else if after_pointer l m || after_pointer o m' then
                       coincide l o && same_prefix l.lo m m'
                     else true)
                   m')
            members)
        m)
    members

let analyse ?(bits_allowed = true) file =
  let us = unions file in
  let uses = collect_uses file in
  let accessed ci = (uses ci).u_accessed in
  List.filter_map
    (fun ci ->
      match ci.cfields with
      | None | Some [] -> None
      | Some fields ->
          let t = Cil_const.mk_tcomp ci in
          let size = bytes t and align = Cil.bytesAlignOf t in
          let u = uses ci in
          let plain = ci.cattr = [] && List.for_all (fun fi -> fi.falignas = None) fields in
          let member_leaves () =
            List.map (fun fi -> leaves ~accessed fi.ftype 0 (Field (fi, NoOffset))) u.u_accessed
          in
          let uniform =
            if not plain then Error "an attribute or an _Alignas member"
            else if List.exists (fun fi -> fi.fbitfield <> None) u.u_accessed then Error "a bit-field"
            else if u.u_accessed = [] then Error "no member accessed"
            else if u.u_nested_whole then Error "a union inside a member is read or written whole"
            else
              match uniform_type ~accessed t with
              | Error why -> Error why
              | Ok cell ->
                  let cs = bytes cell in
                  if size mod cs <> 0 || Cil.bytesAlignOf cell <> align then
                    Error "the cell type does not fill the union"
                  else Ok (cell, size / cs)
          in
          let bitsable () =
            if not bits_allowed then Error "the checks of uninitialised reads"
            else if not plain then Error "an attribute or an _Alignas member"
            else if not (List.mem size [ 1; 2; 4; 8 ]) then Error (Printf.sprintf "its size, %d bytes" size)
            else if u.u_accessed = [] then Error "no member accessed"
            else if u.u_inner_addr then Error "an address inside it is taken"
            else if u.u_var_index then Error "a subscript that is not a constant"
            else if u.u_nested_whole then Error "a union inside a member is read or written whole"
            else
              match unsigned_of_bytes size with
              | Some w when Cil.bytesAlignOf w = align -> (
                  match member_leaves () with
                  | exception Too_many_leaves -> Error "too many scalars"
                  | ms ->
                      if
                        List.for_all
                          (List.for_all (fun l ->
                               match l.kind with
                               | Int | Bitfield -> true
                               | Float -> l.width = 32 || l.width = 64
                               | Pointer | Long_double -> false))
                          ms
                      then Ok ()
                      else Error "a pointer or a long double")
              | _ -> Error "an unsigned integer of its size has another alignment"
          in
          let shape, not_uniform, not_bits =
            match uniform with
            | Ok (cell, n) -> (Uniform (cell, n), "", "")
            | Error nu -> (
                match bitsable () with
                | Ok () -> (Bits size, nu, "")
                | Error nb -> (
                    match member_leaves () with
                    | exception Too_many_leaves ->
                        (* too large to compare leaf by leaf: clean when no
                           member holds a pointer *)
                        let has_ptr =
                          List.exists (fun fi -> type_has_pointer fi.ftype) u.u_accessed
                        in
                        ((if has_ptr then Refused "int-pointer-cast: a large union with pointers" else Bytes), nu, nb)
                    | ms ->
                        if List.exists (List.exists (fun l -> l.kind = Long_double)) ms then
                          (Refused "long-double-in-byte-region: a long double in a union kept in bytes", nu, nb)
                        else if pointer_clean ms then (Bytes, nu, nb)
                        else
                          ( Refused
                              "int-pointer-cast: a pointer member overlaps a member of another type, \
                               which reads the pointer's bytes",
                            nu,
                            nb )))
          in
          Some
            { comp = ci;
              size;
              align;
              accessed = u.u_accessed;
              whole = u.u_whole;
              inner_addr = u.u_inner_addr;
              var_index = u.u_var_index;
              nested_whole = u.u_nested_whole;
              shape;
              not_uniform;
              not_bits })
    us

let shape_name = function
  | Uniform (t, n) -> Format.asprintf "uniform %a[%d]" Printer.pp_typ t n
  | Bits n -> Printf.sprintf "bits %d" (8 * n)
  | Bytes -> "bytes"
  | Refused why -> "refused (" ^ why ^ ")"

(* One line per union left after UnionFold, for counting shapes over a
   corpus. *)
let report ?bits_allowed () =
  let file = Ast.get () in
  List.iter
    (fun i ->
      let flags =
        List.filter_map Fun.id
          [ (if i.whole then Some "whole" else None);
            (if i.inner_addr then Some "inner-address" else None);
            (if i.var_index then Some "variable-subscript" else None) ]
      in
      Options.result "union %s: size %d, align %d, accessed {%s}, uses {%s}, shape %s%s%s" i.comp.cname i.size
        i.align
        (String.concat ", " (List.map (fun fi -> fi.fname) i.accessed))
        (String.concat ", " flags) (shape_name i.shape)
        (if i.not_uniform = "" then "" else "; not uniform: " ^ i.not_uniform)
        (if i.not_bits = "" then "" else "; not bits: " ^ i.not_bits))
    (analyse ?bits_allowed file)

(* The brace initialisers of the local variables of [fd] whose type
   satisfies [has], made assignments after the declaration, which the passes
   that give a union another representation then rewrite as they do every
   other access.  A structure's initialiser names every field (the front
   end completes it); an array's may leave elements out, which are zero
   and are written as such.  The bytes of a union its initialiser does not name
   are left indeterminate, as C leaves them. *)
let explode_local_inits ~has fd =
  let unsupported fmt = Format.kasprintf (fun s -> raise (Transform.Unsupported s)) fmt in
  let vis =
    object
      inherit Visitor.frama_c_inplace

      method! vinst i =
        match i with
        | Local_init (v, AssignInit (CompoundInit _ as init), loc) when has v.vtype ->
            let rec go off init acc =
              match init with
              | SingleInit e -> Set ((Var v, off), e, loc) :: acc
              | CompoundInit (t, l) ->
                  (* the elements an array's initialiser leaves out are zero *)
                  let missing =
                    match Ast_types.unroll_node t with
                    | TArray (elt, len) when List.length l < Z.to_int (len_of_array len) ->
                        let n = Z.to_int (len_of_array len) in
                        if n > leaf_limit then
                          unsupported
                            "union: %a: the initialiser of %s, which holds a union, leaves elements of \
                             an array of %d out"
                            Fileloc.pretty loc v.vname n;
                        let given = Hashtbl.create 8 in
                        List.iter
                          (fun (o, _) ->
                            match o with
                            | Index (e, _) ->
                                Option.iter (fun z -> Hashtbl.replace given (Z.to_int z) ()) (Cil.constFoldToInt e)
                            | _ -> ())
                          l;
                        List.filter_map
                          (fun k ->
                            if Hashtbl.mem given k then None
                            else Some (Index (Cil.integer ~loc k, NoOffset), Cil.makeZeroInit ~loc elt))
                          (List.init n Fun.id)
                    | _ -> []
                  in
                  List.fold_left (fun acc (o, i) -> go (append_offset off o) i acc) acc (l @ missing)
            in
            v.vdefined <- false;
            Cil.ChangeTo (List.rev (go NoOffset init []))
        | _ -> Cil.SkipChildren
    end
  in
  ignore (Visitor.visitFramacFunction vis fd)
