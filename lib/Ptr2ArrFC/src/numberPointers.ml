(* Pointers that are numbers: casts between integers and pointers in a
   program where no such cast touches an object.

   A program packs an integer into a pointer and reads it back, never using
   the pointer as one: a thread's number given to pthread_create as [(void
   * )i] and read by the start function as [(long)arg], a sentinel [(void
   * )1] compared with other sentinels, an error number returned in a
   pointer.  GCC converts an integer to a pointer and back by keeping the
   bits (extending by the integer's signedness into a wider pointer,
   sign-extending a pointer into a wider integer; C leaves both conversions
   implementation-defined, C11 6.3.2.3p5-6, and this relies on GCC's), so
   such a pointer is the integer it was made from.

   [run ()] decides, before the fragment check, whether every cast between
   an integer and a pointer in the program is of that kind, and if so
   sets [Fragment.number_pointers] and switches the points-to analysis to
   follow values through integers ([PointsTo.track_integers]);
   the fragment check then lets them pass and the transformation keeps the
   number as the value of the index (NULL stays 0).  Otherwise it records
   nothing and leaves the analysis as it is, and the fragment check refuses
   the casts as before.  It returns the number of casts admitted.

   A cast is admitted when, in the analysis that follows values through
   integers,
   - the class of its operand is no region: it holds no object and is never
     dereferenced, so no value of the class is, or was computed from, an
     object's address, and none is read through;
   - the class is not tagged: it holds no function number and no non-object
     number, whose index is not the integer they were made from;
   - for an integer converted to a pointer, the index's type (int) loses
     nothing: a pointer is as wide as an int, or the integer's type lies
     within int's values, or it is a constant that does.
   And no pointer arithmetic is done on a pointer whose class is no region,
   which may be a number (an address steps by bytes, the number kept for it
   would step by one).

   What this does not preserve: such a pointer never equals a pointer to an
   object here (pointers of different classes are equal only when both are
   NULL), while under GCC a number may happen to be an object's address.  A
   program that relies on that is outside what the transformation claims.

   The address model, tried when some cast is not of that kind: the program
   is admitted with [Fragment.address_model] set as well.  A region that a
   cast observes (the class of the cast's operand) then gives its pointers
   numeric addresses, base + stride * index, in a range of its own; a
   pointer of a class that is no region holds the number it was made from;
   and every pointer is as wide as the machine's, so no cast loses bits and
   arithmetic on a number is exact.  The layout is one that satisfies what
   a C program may assume of addresses (NULL is 0, live objects do not
   overlap, an object is aligned for its type, no object lies in the lowest
   2^16 addresses or in the upper half of the address range) and is not the
   one GCC's output would have: a program whose behaviour depends on more
   than that is outside what the transformation claims.  It is refused when
   - a class a cast observes may hold a non-object number, which is not
     the integer it was made from (a function number is admitted: read as
     an integer it is a number of the upper half of the address range,
     which no object's address is, and a function's address is no more);
   - an integer that may carry an object's address (its class is a region
     that holds an object) is passed to a function the program does not
     define and the transformation does not model, which could turn it
     back into a pointer unseen;
   - in a safety mode, an integer that may carry an object's address reaches
     a cast to a pointer in a way the shadow of the address cannot follow
     (see [carriers]). *)

open Cil_types

type cast = { e : exp; operand : exp; to_pointer : bool }

let candidates () =
  let found = ref [] in
  let visitor =
    object
      inherit Visitor.frama_c_inplace

      method! vexpr e =
        (match e.enode with
         | CastE (t, e') -> (
             match Fragment.int_pointer_cast t e' with
             | Some to_pointer -> found := { e; operand = e'; to_pointer } :: !found
             | None -> ())
         | _ -> ());
        Cil.DoChildren
    end
  in
  Visitor.visitFramacFileSameGlobals visitor (Ast.get ());
  List.rev !found

(* Does converting [e] to a pointer and keeping the result in an int lose
   nothing? *)
let fits_index e =
  let int_bits = Cil.bitsSizeOf Cil_const.intType in
  if Cil.bitsSizeOf Cil_const.voidPtrType = int_bits then true
  else
    let t = Cil.typeOf e in
    let bits = Cil.bitsSizeOf t in
    (if Cil.isSignedInteger t then bits <= int_bits else bits < int_bits)
    ||
    match Cil.constFoldToInt e with
    | Some z ->
        let bound = Z.shift_left Z.one (int_bits - 1) in
        Z.leq (Z.neg bound) z && Z.lt z bound
    | None -> false

(* [None] when every cast is admitted with the address model, or why not,
   with a place. *)
let address_refusal casts st regs =
  let tagged c =
    if (PointsTo.find (PointsTo.ptee st c.operand)).nonobj then
      Some (c.e.eloc, "its class may hold a non-object number")
    else None
  in
  (* the functions that read an integer argument as a number only: the
     modelled ones, and the verifier's and this tool's own *)
  let reads_numbers f =
    let prefixed p =
      String.length f.vname >= String.length p && String.sub f.vname 0 (String.length p) = p
    in
    List.mem f.vname PointsTo.allocators
    || List.mem f.vname Fragment.memory_functions
    || List.mem f.vname Fragment.string_functions
    || List.mem f.vname [ "free"; "abort"; "exit"; "_Exit"; "__assert_fail" ]
    || List.exists prefixed [ "__VERIFIER_"; "__p2a_"; "__builtin_"; "__fc_" ]
  in
  match List.find_map tagged casts with
  | Some r -> Some r
  | None ->
      let found = ref None in
      let carries a =
        Ast_types.is_integral (Cil.typeOf a)
        &&
        match Regions.find regs (PointsTo.ptee st a) with
        | Some reg -> reg.objects <> []
        | None -> false
      in
      let visitor =
        object
          inherit Visitor.frama_c_inplace

          method! vinst i =
            (match i with
             | Call (_, Var f, args, loc)
             | Local_init (_, ConsInit (f, args, _), loc)
               when !found = None
                    && (not (PointsTo.is_defined f))
                    && (not (reads_numbers f))
                    && List.exists carries args ->
                 found :=
                   Some
                     ( loc,
                       Printf.sprintf
                         "an integer that may carry an address is passed to %s, which the \
                          program does not define"
                         f.vname )
             | _ -> ());
            Cil.DoChildren
        end
      in
      Visitor.visitFramacFileSameGlobals visitor (Ast.get ());
      !found

(* The integer variables that hold the shadow of the address they may carry
   (the address model in a safety mode), by variable id, or why some cast
   cannot be given a shadow.

   In a safety mode a pointer made from an integer needs the shadow of the
   pointer the integer was made from.  The shadow follows the integer
   through what can be read off the program text: a conversion of a pointer
   to an integer has the pointer's shadow, a conversion between integers
   keeps it, an arithmetic or bitwise operation has the shadow of its
   operand that carries an address (none when both do), and a variable as
   wide as a pointer whose address is not taken and that is no parameter
   holds a shadow beside its value, when every assignment to it is of such
   an expression.  An integer that reaches a cast any other way (through a
   parameter, a result, a field, a cell) has no shadow to give, and the
   program is refused when its class holds an object; when it holds none
   the integer is a number, whose pointer has the shadow of no block. *)
let carriers casts st regs =
  let holds e =
    match Regions.find regs (PointsTo.ptee st e) with
    | Some reg -> reg.objects <> []
    | None -> false
  in
  let ptr_bits = Cil.bitsSizeOf Cil_const.voidPtrType in
  let candidate v =
    Ast_types.is_integral v.vtype
    && Cil.bitsSizeOf v.vtype = ptr_bits
    && (not v.vformal)
    && not (Hashtbl.mem st.PointsTo.address_taken v.vid)
  in
  let bad = Hashtbl.create 16 in
  let rec known e =
    match e.enode with
    | Const _ | SizeOf _ | SizeOfE _ | AlignOf _ | AlignOfE _ -> true
    | CastE (_, e') -> known e'
    | _ when Ast_types.is_ptr (Cil.typeOf e) -> true
    | Lval (Var v, NoOffset) when candidate v -> not (Hashtbl.mem bad v.vid)
    | BinOp ((Lt | Gt | Le | Ge | Eq | Ne | LAnd | LOr), _, _, _) | UnOp (LNot, _, _) -> true
    | BinOp (_, a, b, _) -> known a && known b
    | UnOp (_, a, _) -> known a
    | _ -> not (holds e)
  in
  let changed = ref true in
  let mark v =
    if not (Hashtbl.mem bad v.vid) then begin
      Hashtbl.replace bad v.vid ();
      changed := true
    end
  in
  let self v = Cil.evar v in
  let defs =
    object
      inherit Visitor.frama_c_inplace

      method! vinst i =
        (match i with
         | Set ((Var v, NoOffset), e, _) | Local_init (v, AssignInit (SingleInit e), _)
           when candidate v ->
             if not (known e) then mark v
         | Call (Some (Var v, NoOffset), f, args, _) when candidate v -> (
             match (f, args) with
             | Var f, [ a ] when PointsTo.is_reduction f ->
                 if not (known a) then mark v
             | _ -> if holds (self v) then mark v)
         | Local_init (v, ConsInit _, _) when candidate v -> if holds (self v) then mark v
         | _ -> ());
        Cil.DoChildren

      method! vglob_aux g =
        (match g with
         | GVar (v, { init = Some _ }, _) when candidate v ->
             (* an initialiser is not followed *)
             if holds (self v) then mark v
         | _ -> ());
        Cil.DoChildren
    end
  in
  while !changed do
    changed := false;
    Visitor.visitFramacFileSameGlobals defs (Ast.get ())
  done;
  let unknown c =
    if c.to_pointer && holds c.operand && not (known c.operand) then
      Some
        ( c.e.eloc,
          "the integer may carry an address that the program text does not follow to a pointer" )
    else None
  in
  match List.find_map unknown casts with
  | Some r -> Error r
  | None ->
      let found = Hashtbl.create 16 in
      let collect =
        object
          inherit Visitor.frama_c_inplace

          method! vvrbl v =
            if candidate v && (not (Hashtbl.mem bad v.vid)) && holds (self v) then
              Hashtbl.replace found v.vid ();
            Cil.SkipChildren
        end
      in
      Visitor.visitFramacFileSameGlobals collect (Ast.get ());
      Ok found

(* [None] when every cast is admitted, or why the first one that is not is
   not, with its place. *)
let refusal casts st regs =
  let why c =
    let n = PointsTo.find (PointsTo.ptee st c.operand) in
    if Regions.find regs n <> None then
      Some "its class holds an object or is dereferenced"
    else if n.tag then Some "its class may hold a function number or a non-object number"
    else if c.to_pointer && not (fits_index c.operand) then
      Some "the integer does not fit the index's type"
    else None
  in
  match List.find_map (fun c -> Option.map (fun w -> (c.e.eloc, w)) (why c)) casts with
  | Some r -> Some r
  | None ->
      (* a class that is no region holds NULL and numbers only: arithmetic on
         its pointers is on a number (or on NULL, which is undefined) *)
      let arithmetic = ref None in
      let visitor =
        object
          inherit Visitor.frama_c_inplace

          method! vexpr e =
            (match e.enode with
             | BinOp ((PlusPI | MinusPI | MinusPP), p, _, _)
               when !arithmetic = None && Regions.find regs (PointsTo.ptee st p) = None ->
                 arithmetic :=
                   Some (e.eloc, "pointer arithmetic on a pointer that may be a number")
             | _ -> ());
            Cil.DoChildren
        end
      in
      Visitor.visitFramacFileSameGlobals visitor (Ast.get ());
      !arithmetic

(* [safety]: a safety mode is on.  The result: the number of casts admitted
   and whether with the address model. *)
let run ~safety () =
  match candidates () with
  | [] -> (0, false)
  | casts -> (
      PointsTo.track_integers := true;
      let refused =
        (* the analysis and the partition are run here on a program the
           fragment check has not seen yet, which may hold forms they were
           not written for; any failure means the casts are not admitted *)
        try
          let st = PointsTo.analyse () in
          let regs = Regions.compute st in
          match refusal casts st regs with
          | None -> `Numbers
          | Some (loc, why) -> (
              Options.feedback
                "the casts between integers and pointers are not all of numbers (%a: %s)"
                Fileloc.pretty loc why;
              match address_refusal casts st regs with
              | Some r -> `Refused r
              | None when not safety -> `Addresses
              | None -> (
                  (* a safety mode: every pointer made from an integer needs
                     a shadow *)
                  match carriers casts st regs with
                  | Ok _ -> `Addresses
                  | Error r -> `Refused r))
        with
        | (Out_of_memory | Stack_overflow | Sys.Break) as e -> raise e
        | e -> `Refused (Fileloc.unknown, "the analysis failed: " ^ Printexc.to_string e)
      in
      match refused with
      | `Numbers ->
          Fragment.number_pointers := true;
          (List.length casts, false)
      | `Addresses ->
          Fragment.number_pointers := true;
          Fragment.address_model := true;
          (List.length casts, true)
      | `Refused (loc, why) ->
          PointsTo.track_integers := false;
          Options.feedback
            "the casts between integers and pointers are not admitted (%a: %s)"
            Fileloc.pretty loc why;
          (0, false))
