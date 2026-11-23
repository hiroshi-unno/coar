(* Unions that are one word of bits: 1, 2, 4 or 8 bytes whose accessed
   members hold only integers, bit-fields, floats and doubles (UnionShape's
   shape [Bits]).  newlib's [union { float value; __uint32_t word; }] and
   [union { double value; struct { __uint32_t lsw; __uint32_t msw; } parts; }]
   are the commonest; [union { unsigned i[2]; long long j; }] and a word
   overlaid with a structure of bit-fields are others.  A union whose
   accessed members have different types is outside the fragment, and these
   need nothing a byte region has except the bits.

   Before the fragment check, such a union U of N bytes becomes a structure
   holding one unsigned N-byte integer [__p2a_bits], the union's bytes least
   significant first, as the x86 machines (ILP32 and LP64, both
   little-endian) store them.  Every access to a scalar inside a member (a
   leaf, at bit position o and w bits wide) becomes an access to those bits:

   - an integer leaf is read as [(T)(bits / 2^o % 2^w)] and written as
     [bits = (uN)(uW)v * 2^o + bits % 2^o + bits / 2^(o+w) * 2^(o+w)], uW
     the unsigned type of the leaf's width (the terms whose power is 1 or
     2^8N left out).  Division and remainder by powers of two, not shifts
     and masks: the consumers read integers mathematically, where these are
     what the bit operations compute on unsigned values;
   - a bit-field leaf likewise with its own position and width; a signed one
     is read as the value less 2^w when its top bit is set, and one is
     written as the value modulo 2^w (C's conversion to the field's width);
   - a float or double leaf is read as [__p2a_b2f_w] of its w bits and
     written as the w bits [__p2a_f2b_w(v)] (see
     Fragment.float_bits_functions: the IEEE 754 binary32 or binary64
     encoding, the representation of float and double on x86).

   A structure inside a member read or written whole is read or written
   leaf by leaf.  A local variable's brace initialiser that reaches such a
   union becomes assignments after the declaration (the bytes of the union
   the initialiser does not name are then indeterminate, as C leaves them),
   and a global's becomes the constant of the bits.

   Why the meaning does not change: every member of a union starts at its
   beginning, and reading a member other than the one last stored
   reinterprets the bytes in the new type (C11 6.5.2.3p3, footnote 95,
   6.2.6.1).  The bits hold exactly those bytes: a write of a leaf sets its
   bits and keeps the others, which is what the formula computes (the bytes
   of a union a narrower member does not cover, and a structure's padding,
   keep their values, one of the behaviours C allows and the one compilers
   have).  A copy of the whole union copies the structure, so all N bytes.
   A member never accessed is never read or written by itself.

   Not applied with --uninit=check: writing part of the bits reads the
   rest, which the check would report as an uninitialised read where the
   program reads nothing. *)

open Cil_types

let loc0 = Fileloc.unknown

let unsupported fmt = Format.kasprintf (fun s -> raise (Transform.Unsupported s)) fmt

type cand = {
  n : int;  (** bytes *)
  bits : fieldinfo;  (** the field that replaces the members *)
  btype : typ;
}

(* A scalar inside a member: bit position, width, how it is read. *)
type piece = { lo : int; width : int; kind : UnionShape.kind; ptype : typ }

let pow2 k = Z.shift_left Z.one k

let ikind_of t = match Ast_types.unroll_node t with TInt k -> k | _ -> assert false

let const bt z = Cil.kinteger64 ~loc:loc0 ~kind:(ikind_of bt) z
let bin op a b t = Cil.new_exp ~loc:loc0 (BinOp (op, a, b, t))
let cast t e = Cil.new_exp ~loc:loc0 (CastE (t, e))

let unsigned_of_bits w = Option.get (UnionShape.unsigned_of_bytes (w / 8))

(* The unsigned type of the size of integer type [t]. *)
let unsigned_like t = unsigned_of_bits (Cil.bitsSizeOf t)

let is_signed t =
  match Ast_types.unroll_node t with
  | TInt k -> Cil.isSigned k
  | TEnum ei -> Cil.isSigned ei.ekind
  | _ -> false

(* The scalars of type [t] at bit [base], each with the offset that reaches
   it. *)
let rec pieces base path t =
  let here o = UnionShape.append_offset path o in
  match Ast_types.unroll_node t with
  | TInt _ | TEnum _ -> [ (path, { lo = base; width = Cil.bitsSizeOf t; kind = Int; ptype = t }) ]
  | TFloat _ -> [ (path, { lo = base; width = Cil.bitsSizeOf t; kind = Float; ptype = t }) ]
  | TArray (elt, len) ->
      let n = Z.to_int (UnionShape.len_of_array len) in
      let w = Cil.bitsSizeOf elt in
      List.concat
        (List.init n (fun i -> pieces (base + (i * w)) (here (Index (Cil.integer ~loc:loc0 i, NoOffset))) elt))
  | TComp ci when ci.cstruct ->
      List.concat_map
        (fun fi ->
          let off, width = Cil.fieldBitsOffset fi in
          match fi.fbitfield with
          | Some _ ->
              if fi.fname = "" || width = 0 then []
              else
                [ ( here (Field (fi, NoOffset)),
                    { lo = base + off; width; kind = Bitfield; ptype = fi.ftype } ) ]
          | None -> pieces (base + off) (here (Field (fi, NoOffset))) fi.ftype)
        (Option.value ~default:[] ci.cfields)
  | _ -> unsupported "union: a member of a union of bits holds something that is not a number"

let run () =
  let file = Ast.get () in
  let infos = UnionShape.analyse file in
  let cands : (int, cand) Hashtbl.t = Hashtbl.create 8 in
  List.iter
    (fun (i : UnionShape.info) ->
      match (i.shape, i.comp.cfields) with
      | Bits n, Some (fi :: _) ->
          let btype = Option.get (UnionShape.unsigned_of_bytes n) in
          let bits =
            { fi with
              fname = "__p2a_bits";
              forder = 0;
              ftype = btype;
              fbitfield = None;
              falignas = None;
              fattr = [];
              faddrof = false;
              fsize_in_bits = None;
              foffset_in_bits = None }
          in
          Hashtbl.replace cands i.comp.ckey { n; bits; btype }
      | _ -> ())
    infos;
  if Hashtbl.length cands = 0 then 0
  else begin
    let is_cand ci = (not ci.cstruct) && Hashtbl.mem cands ci.ckey in
    let rec type_has_cand seen t =
      match Ast_types.unroll_node t with
      | TArray (t', _) -> type_has_cand seen t'
      | TComp ci ->
          is_cand ci
          || (not (Hashtbl.mem seen ci.ckey))
             && begin
                  Hashtbl.add seen ci.ckey ();
                  List.exists (fun fi -> type_has_cand seen fi.ftype) (Option.value ~default:[] ci.cfields)
                end
      | _ -> false
    in
    let has_cand t = type_has_cand (Hashtbl.create 4) t in
    (* the declarations of the reinterpretation functions, added before the
       first function *)
    let added = ref [] in
    let fn name ret params =
      match LibModels.find_function file name with
      | Some vi -> vi
      | None -> (
          match List.find_opt (fun (vi : varinfo) -> vi.vname = name) !added with
          | Some vi -> vi
          | None ->
              let t = Cil_const.mk_tfun ret (Some (List.map (fun (n, t) -> (n, t, [])) params)) false in
              let vi = Cil.makeGlobalVar name t in
              Cil.setFormalsDecl vi t;
              Globals.Functions.replace_by_declaration (Cil.empty_funspec ()) vi loc0;
              added := vi :: !added;
              vi)
    in
    (* the outermost candidate union on the path [off] of [host]: the lvalue
       of its bits, the candidate, and the member with the rest of the path *)
    let rec split acc = function
      | Field (fi, rest) -> (
          match Hashtbl.find_opt cands fi.fcomp.ckey with
          | Some c when (not fi.fcomp.cstruct) && fi != c.bits -> Some (List.rev acc, fi, rest, c)
          | _ -> split (`F fi :: acc) rest)
      | Index (e, rest) -> split (`I e :: acc) rest
      | NoOffset -> None
    in
    let rebuild steps last =
      List.fold_right (fun s off -> match s with `F fi -> Field (fi, off) | `I e -> Index (e, off)) steps last
    in
    (* what the path selects: the bits lvalue, the candidate and either one
       scalar or the scalars of an aggregate, each with its path below *)
    let hit (host, off) =
      match split [] off with
      | None -> None
      | Some (prefix, fi, rest, c) ->
          let lbits = (host, rebuild prefix (Field (c.bits, NoOffset))) in
          let base, width = Cil.bitsOffset fi.ftype rest in
          let t = Cil.typeOffset fi.ftype rest in
          let is_bitfield =
            let rec last = function
              | Field (g, NoOffset) -> g.fbitfield <> None
              | Field (_, o) | Index (_, o) -> last o
              | NoOffset -> false
            in
            last rest
          in
          let sel =
            if is_bitfield then `Scalar { lo = base; width; kind = Bitfield; ptype = t }
            else
              match Ast_types.unroll_node t with
              | TInt _ | TEnum _ -> `Scalar { lo = base; width; kind = Int; ptype = t }
              | TFloat _ -> `Scalar { lo = base; width; kind = Float; ptype = t }
              | _ -> `Aggregate (t, pieces base NoOffset t)
          in
          Some (c, lbits, sel)
    in
    let mentions_cand off = split [] off <> None in
    (* the value of piece [p] from the bits [b]; a float's goes through a
       call, given to [emit] *)
    let read ~loc ~emit ~temp c b p =
      let bt = c.btype in
      let v = if p.lo = 0 then b else bin Div b (const bt (pow2 p.lo)) bt in
      let v = if p.lo + p.width = 8 * c.n then v else bin Mod v (const bt (pow2 p.width)) bt in
      match p.kind with
      | Int -> cast p.ptype v
      | Bitfield ->
          if is_signed p.ptype then
            (* the value less 2^w when the top bit is set *)
            let ll = Cil_const.longLongType in
            let top = bin Div (Cil.copy_exp v) (const bt (pow2 (p.width - 1))) bt in
            cast p.ptype
              (bin MinusA (cast ll v) (bin Mult (cast ll top) (const ll (pow2 p.width)) ll) ll)
          else cast p.ptype v
      | Float ->
          let uw = unsigned_of_bits p.width in
          let b2f, _ = Fragment.float_bits_functions p.width in
          let f = fn b2f p.ptype [ ("b", uw) ] in
          let tmp = temp "__p2a_fb" p.ptype in
          emit (Call (Some (Cil.var tmp), Var f, [ cast uw v ], loc));
          Cil.new_exp ~loc (Lval (Cil.var tmp))
      | Pointer | Long_double -> assert false
    in
    (* the instructions that write [v] to piece [p] of the bits [lbits] *)
    let write ~loc ~temp c lbits p v =
      let bt = c.btype in
      let b () = Cil.new_exp ~loc (Lval lbits) in
      let pre, x =
        match p.kind with
        | Int -> ([], cast bt (cast (unsigned_of_bits p.width) (cast p.ptype v)))
        | Bitfield ->
            let x = cast bt (cast (unsigned_like p.ptype) (cast p.ptype v)) in
            ([], if p.width = 8 * c.n then x else bin Mod x (const bt (pow2 p.width)) bt)
        | Float ->
            let uw = unsigned_of_bits p.width in
            let _, f2b = Fragment.float_bits_functions p.width in
            let f = fn f2b uw [ ("v", p.ptype) ] in
            if p.lo = 0 && p.width = 8 * c.n then ([ Call (Some lbits, Var f, [ cast p.ptype v ], loc) ], b ())
            else
              let tmp = temp "__p2a_fw" uw in
              ( [ Call (Some (Cil.var tmp), Var f, [ cast p.ptype v ], loc) ],
                cast bt (Cil.new_exp ~loc (Lval (Cil.var tmp))) )
        | Pointer | Long_double -> assert false
      in
      if p.lo = 0 && p.width = 8 * c.n then
        match p.kind with Float -> pre | _ -> pre @ [ Set (lbits, x, loc) ]
      else
        let x = if p.lo = 0 then x else bin Mult x (const bt (pow2 p.lo)) bt in
        let lo = if p.lo = 0 then None else Some (bin Mod (b ()) (const bt (pow2 p.lo)) bt) in
        let hi =
          if p.lo + p.width = 8 * c.n then None
          else
            let q = const bt (pow2 (p.lo + p.width)) in
            Some (bin Mult (bin Div (b ()) q bt) (Cil.copy_exp q) bt)
        in
        let sum = List.fold_left (fun a t -> bin PlusA a t bt) x (List.filter_map Fun.id [ lo; hi ]) in
        pre @ [ Set (lbits, sum, loc) ]
    in
    let count = ref 0 in
    (* 1. sizeof and _Alignof of an expression through a member: the type's *)
    let sizeofs =
      object
        inherit Visitor.frama_c_inplace

        method! vexpr e =
          let through e' =
            let found = ref false in
            ignore
              (Visitor.visitFramacExpr
                 (object
                    inherit Visitor.frama_c_inplace
                    method! vlval (_, off) = if mentions_cand off then found := true; Cil.DoChildren
                  end)
                 e');
            !found
          in
          match e.enode with
          | SizeOfE e' when through e' -> Cil.ChangeTo (Cil.new_exp ~loc:e.eloc (SizeOf (Cil.typeOf e')))
          | AlignOfE (e', p) when through e' ->
              Cil.ChangeTo (Cil.new_exp ~loc:e.eloc (AlignOf (Cil.typeOf e', p)))
          | _ -> Cil.DoChildren
      end
    in
    Visitor.visitFramacFileSameGlobals sizeofs file;
    (* 3. the accesses *)
    let rewrite =
      object (self)
        inherit Visitor.frama_c_inplace

        method private temp name t = Cil.makeTempVar (Option.get self#current_func) ~name t

        method! vexpr e =
          match e.enode with
          | Lval lv when hit lv <> None ->
              Cil.ChangeDoChildrenPost
                ( e,
                  fun e ->
                    match e.enode with
                    | Lval lv -> (
                        match hit lv with
                        | Some (c, lbits, sel) -> (
                            incr count;
                            let loc = e.eloc in
                            let b () = Cil.new_exp ~loc (Lval lbits) in
                            let emit i = self#queueInstr [ i ] in
                            let temp = self#temp in
                            match sel with
                            | `Scalar p -> read ~loc ~emit ~temp c (b ()) p
                            | `Aggregate (t, ps) ->
                                let tmp = self#temp "__p2a_ua" t in
                                List.iter
                                  (fun (path, p) ->
                                    let v = read ~loc ~emit ~temp c (b ()) p in
                                    emit (Set ((Var tmp, path), v, loc)))
                                  ps;
                                Cil.new_exp ~loc (Lval (Cil.var tmp)))
                        | None -> e)
                    | _ -> e )
          | _ -> Cil.DoChildren

        method! vinst i =
          let temp = self#temp in
          let store lv v loc =
            match hit lv with
            | None -> None
            | Some (c, lbits, sel) -> (
                incr count;
                match sel with
                | `Scalar p -> Some (write ~loc ~temp c lbits p v)
                | `Aggregate (t, ps) ->
                    (* the value is an lvalue of the aggregate's type, or is
                       made one *)
                    let pre, src =
                      match v.enode with
                      | Lval src -> ([], src)
                      | _ ->
                          let tmp = self#temp "__p2a_uv" t in
                          ([ Set (Cil.var tmp, v, loc) ], Cil.var tmp)
                    in
                    Some
                      (pre
                      @ List.concat_map
                          (fun (path, p) ->
                            let host, off = src in
                            let leaf = Cil.new_exp ~loc (Lval (host, UnionShape.append_offset off path)) in
                            write ~loc ~temp c lbits p leaf)
                          ps))
          in
          match i with
          | Set (lv, _, _) when hit lv <> None ->
              Cil.ChangeDoChildrenPost
                ( [ i ],
                  function
                  | [ Set (lv, v, loc) ] -> Option.value ~default:[ Set (lv, v, loc) ] (store lv v loc)
                  | l -> l )
          | Call (Some lv, _, _, _) when hit lv <> None ->
              Cil.ChangeDoChildrenPost
                ( [ i ],
                  function
                  | [ Call (Some lv, f, args, loc) ] -> (
                      let tmp = self#temp "__p2a_ur" (Cil.typeOfLval lv) in
                      let v = Cil.new_exp ~loc (Lval (Cil.var tmp)) in
                      match store lv v loc with
                      | Some w -> Call (Some (Cil.var tmp), f, args, loc) :: w
                      | None -> [ Call (Some lv, f, args, loc) ])
                  | l -> l )
          | _ -> Cil.DoChildren
      end
    in
    List.iter
      (function
        | GFun (fd, _) ->
            UnionShape.explode_local_inits ~has:has_cand fd;
            ignore (Visitor.visitFramacFunction rewrite fd);
            (* queued reads and split writes are new statements *)
            Cfg.clearCFGinfo ~clear_id:false fd;
            Cfg.cfgFun fd
        | _ -> ())
      file.globals;
    (* 4. the initialisers of globals: the constant of the bits *)
    let const_bits ~what c fi init =
      let exception No in
      let value p e =
        let e = Cil.constFold true e in
        match (p.kind, e.enode) with
        | (Int | Bitfield), _ -> (
            (* a cast to a bit-field's type is not folded: the value under
               it is, and is reduced to the width below *)
            let rec z e =
              match Cil.constFoldToInt e with
              | Some z -> z
              | None -> ( match e.enode with CastE (_, e') -> z e' | _ -> raise No)
            in
            Z.erem (z e) (pow2 p.width))
        | Float, _ -> (
            let rec fl e =
              match e.enode with
              | Const (CReal (r, _, _)) -> r
              | UnOp (Neg, e', _) -> -.fl e'
              | CastE (t, e') when Ast_types.is_float t -> (
                  match Cil.constFoldToInt e' with
                  | Some z when not (Ast_types.is_float (Cil.typeOf e')) -> Z.to_float z
                  | _ -> fl e')
              | _ -> ( match Cil.constFoldToInt e with Some z -> Z.to_float z | None -> raise No)
            in
            let r = fl e in
            if p.width = 32 then Z.erem (Z.of_int32 (Int32.bits_of_float r)) (pow2 32)
            else Z.erem (Z.of_int64 (Int64.bits_of_float r)) (pow2 64))
        | (Pointer | Long_double), _ -> raise No
      in
      let rec go base t init acc =
        match init with
        | SingleInit e -> (
            match pieces base NoOffset t with
            | [ (NoOffset, p) ] -> Z.add acc (Z.mul (value p e) (pow2 p.lo))
            | _ -> raise No)
        | CompoundInit (t, l) ->
            List.fold_left
              (fun acc (o, i) ->
                let off, width = Cil.bitsOffset t o in
                let t' = Cil.typeOffset t o in
                let bitfield = match o with Field (g, NoOffset) -> g.fbitfield <> None | _ -> false in
                if bitfield then
                  match i with
                  | SingleInit e ->
                      Z.add acc
                        (Z.mul (value { lo = base + off; width; kind = Bitfield; ptype = t' } e) (pow2 (base + off)))
                  | CompoundInit _ -> raise No
                else go (base + off) t' i acc)
              acc l
      in
      match go 0 fi.ftype init Z.zero with
      | z -> SingleInit (const c.btype z)
      | exception No -> unsupported "union: the initialiser of %s is not a constant of numbers" what
    in
    let rec fix_init ~what init =
      match init with
      | SingleInit _ -> init
      | CompoundInit (t, l) -> (
          match Ast_types.unroll_node t with
          | TComp ci when is_cand ci -> (
              let c = Hashtbl.find cands ci.ckey in
              incr count;
              match l with
              | [] -> CompoundInit (t, [ (Field (c.bits, NoOffset), SingleInit (const c.btype Z.zero)) ])
              | [ (Field (fi, NoOffset), i) ] ->
                  CompoundInit (t, [ (Field (c.bits, NoOffset), const_bits ~what c fi i) ])
              | _ -> unsupported "union: the initialiser of %s names more than a member of a union" what)
          | _ -> CompoundInit (t, List.map (fun (o, i) -> (o, fix_init ~what i)) l))
    in
    List.iter
      (function
        | GVar (v, ii, _) when has_cand v.vtype ->
            (match ii.init with
             | Some (CInit i) -> ii.init <- Some (CInit (fix_init ~what:v.vname i))
             | _ -> ())
        | _ -> ())
      file.globals;
    (* 5. the unions become structures of their bits *)
    let tags = Hashtbl.create 16 in
    List.iter
      (function GCompTag (ci, _) | GCompTagDecl (ci, _) -> Hashtbl.replace tags ci.cname () | _ -> ())
      file.globals;
    List.iter
      (function
        | GCompTag (ci, _) when is_cand ci ->
            let c = Hashtbl.find cands ci.ckey in
            ci.cfields <- Some [ c.bits ];
            ci.cstruct <- true;
            (* struct and union tags share one name space in C *)
            Hashtbl.remove tags ci.cname;
            if Hashtbl.mem tags ci.cname then begin
              let rec go k =
                let nm = Printf.sprintf "%s__p2a_u%d" ci.cname k in
                if Hashtbl.mem tags nm then go (k + 1) else nm
              in
              ci.cname <- go 0
            end;
            Hashtbl.replace tags ci.cname ();
            assert (Cil.bitsSizeOf (Cil_const.mk_tcomp ci) = 8 * c.n)
        | _ -> ())
      file.globals;
    file.globals <-
      Defunc.insert_before_functions
        (List.rev_map (fun vi -> GFunDecl (Cil.empty_funspec (), vi, loc0)) !added)
        file.globals;
    Fragment.mark_ast_changed ();
    max !count 1
  end
