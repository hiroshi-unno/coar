(* Enumeration constants typed as int, as C requires, where the front end
   (Frama-C 33) gives them the enumeration's underlying type.

   C11 6.4.4.3p2 and 6.7.2.2p3: an enumeration constant has type int (and
   its value is representable as an int); the enumerated type itself is
   compatible with an implementation-defined integer type, which GCC and
   Clang make unsigned int when no constant is negative.  The front end
   retypes every constant to that underlying type, so with [enum { K = 3 }]
   and an int [x], [x * K] is typed as an unsigned multiplication and
   [x < K] as an unsigned comparison: a signed overflow in the first is no
   longer an overflow, and the second is false for a negative [x].  The
   front end's option that makes the underlying type int as well
   ([-enums int]) would change the enumerated type, which C leaves to the
   implementation and GCC makes unsigned, so this pass changes the
   constants only.

   The pass runs on the parse tree, before any type is known, and writes
   each use of a constant [K] as [((int)K)], whose type is int and whose
   value is [K]'s, under two conditions that keep it to constants C
   types as int whatever the scope:
   - every enumeration that defines a constant of that name has all its
     values evaluated here (integer literals, earlier constants, the
     arithmetic, bitwise, shift, comparison, logical and conditional
     operators) and all of them representable as an int.  An enumeration
     with a value outside int (a GCC extension, whose constants C23 and
     GCC give the enumerated type) or a value this pass cannot evaluate (a
     cast, a sizeof) is left alone;
   - the name is declared as nothing else anywhere in the file (a
     variable, a parameter, a function, a type or a field of that name),
     so no use of the name can mean another entity.
   A constant left alone keeps the front end's typing, as before.

   Contract: [transform] is applied by the front end to every parsed file
   when [enabled ()] holds; it changes only uses of such constants, each
   into an expression of type int with the same value. *)

module C = Cabs

let enabled = ref (fun () -> false)

let int_min = Z.neg (Z.shift_left Z.one 31)
let int_max = Z.pred (Z.shift_left Z.one 31)
let fits_int v = Z.leq int_min v && Z.leq v int_max

(* The value of an integer literal's text: decimal, octal, hexadecimal or
   binary digits, then any of the suffixes u, l, ll in either case. *)
let literal_with convert text =
  let s = String.lowercase_ascii text in
  let n = String.length s in
  let rec digits_end i = if i > 0 && (s.[i - 1] = 'u' || s.[i - 1] = 'l') then digits_end (i - 1) else i in
  let d = String.sub s 0 (digits_end n) in
  let body, base =
    if String.length d > 2 && (String.sub d 0 2 = "0x" || String.sub d 0 2 = "0b") then
      (String.sub d 2 (String.length d - 2), if d.[1] = 'x' then 16 else 2)
    else if String.length d > 1 && d.[0] = '0' then (String.sub d 1 (String.length d - 1), 8)
    else (d, 10)
  in
  if body = "" then None
  else try Some (convert base body) with Invalid_argument _ -> None

let literal = literal_with Z.of_string_base

let bool b = if b then Z.one else Z.zero

(* The value of an enumerator's expression, given the constants defined so
   far; [None] for anything not listed in the header. *)
let rec eval env e =
  let ( let* ) o f = match o with Some x -> f x | None -> None in
  match e.C.expr_node with
  | C.CONSTANT (C.CONST_INT t) -> literal t
  | C.CONSTANT (C.CONST_CHAR [ c ]) -> Some (Z.of_int64 c)
  | C.PAREN e -> eval env e
  | C.VARIABLE n -> Hashtbl.find_opt env n
  | C.UNARY (C.MINUS, e) -> Option.map Z.neg (eval env e)
  | C.UNARY (C.PLUS, e) -> eval env e
  | C.UNARY (C.BNOT, e) -> Option.map Z.lognot (eval env e)
  | C.UNARY (C.NOT, e) -> Option.map (fun v -> bool (Z.equal v Z.zero)) (eval env e)
  | C.QUESTION (c, a, b) ->
      let* c = eval env c in
      if Z.equal c Z.zero then eval env b else eval env a
  | C.BINARY (op, a, b) -> (
      let* a = eval env a in
      let* b = eval env b in
      match op with
      | C.ADD -> Some (Z.add a b)
      | C.SUB -> Some (Z.sub a b)
      | C.MUL -> Some (Z.mul a b)
      | C.DIV -> if Z.equal b Z.zero then None else Some (Z.div a b)
      | C.MOD -> if Z.equal b Z.zero then None else Some (Z.rem a b)
      | C.SHL -> if Z.lt b Z.zero || Z.gt b (Z.of_int 63) || Z.lt a Z.zero then None else Some (Z.shift_left a (Z.to_int b))
      | C.SHR -> if Z.lt b Z.zero || Z.gt b (Z.of_int 63) || Z.lt a Z.zero then None else Some (Z.shift_right a (Z.to_int b))
      | C.BAND -> Some (Z.logand a b)
      | C.BOR -> Some (Z.logor a b)
      | C.XOR -> Some (Z.logxor a b)
      | C.EQ -> Some (bool (Z.equal a b))
      | C.NE -> Some (bool (not (Z.equal a b)))
      | C.LT -> Some (bool (Z.lt a b))
      | C.GT -> Some (bool (Z.gt a b))
      | C.LE -> Some (bool (Z.leq a b))
      | C.GE -> Some (bool (Z.geq a b))
      | C.AND -> Some (bool ((not (Z.equal a Z.zero)) && not (Z.equal b Z.zero)))
      | C.OR -> Some (bool ((not (Z.equal a Z.zero)) || not (Z.equal b Z.zero)))
      | _ -> None)
  | _ -> None

(* For each enumeration constant's name, whether every enumeration
   defining it has all its values evaluated and within int; and the names
   declared as anything else. *)
let census file =
  let consts : (string, bool) Hashtbl.t = Hashtbl.create 64 in
  let others : (string, unit) Hashtbl.t = Hashtbl.create 256 in
  let values : (string, Z.t) Hashtbl.t = Hashtbl.create 64 in
  let enum items =
    let next = ref (Some Z.zero) and ok = ref true in
    List.iter
      (fun (n, e, _) ->
        let v = match e.C.expr_node with C.NOTHING -> !next | _ -> eval values e in
        (match v with
         | Some v when fits_int v -> Hashtbl.replace values n v
         | _ ->
             Hashtbl.remove values n;
             ok := false);
        next := Option.map Z.succ v)
      items;
    List.iter
      (fun (n, _, _) ->
        let prev = Option.value (Hashtbl.find_opt consts n) ~default:true in
        Hashtbl.replace consts n (prev && !ok))
      items
  in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vtypespec ts =
        (match ts with C.Tenum (_, Some items, _) -> enum items | _ -> ());
        Cil.DoChildren

      method! vname _kind _spec (n, _, _, _) =
        Hashtbl.replace others n ();
        Cil.DoChildren
    end
  in
  ignore (Cabsvisit.visitCabsFile v file);
  (consts, others)

let transform (file : C.file) =
  if not (!enabled ()) then file
  else
    let consts, others = census file in
    let retyped n = Hashtbl.find_opt consts n = Some true && not (Hashtbl.mem others n) in
    if not (Hashtbl.fold (fun n _ acc -> acc || retyped n) consts false) then file
    else
      let v =
        object
          inherit Cabsvisit.nopCabsVisitor

          method! vexpr e =
            match e.C.expr_node with
            | C.VARIABLE n when retyped n ->
                let loc = e.C.expr_loc in
                Cil.ChangeTo
                  { C.expr_loc = loc;
                    expr_node =
                      C.PAREN
                        { C.expr_loc = loc;
                          expr_node = C.CAST (([ C.SpecType C.Tint ], C.JUSTBASE), C.SINGLE_INIT e) } }
            | _ -> Cil.DoChildren
        end
      in
      Cabsvisit.visitCabsFile v file

let () = Frontc.add_syntactic_transformation transform
