(* Uniform unions: every scalar an accessed member holds has one type, at a
   position that is a multiple of its size, with nothing between (UnionShape's
   shape [Uniform]).  The unions of generated numeric code are of this kind,
   [union { float a[1][4]; float b[1][64]; }] being the buffers of a neural
   network's layers, and so is a union of pointers to different types.  A
   union whose accessed members have different types is outside the
   fragment, but through these no value is ever read at a type other than
   the one it was written at: writing through one member and reading
   through another reads the same cells at the same type.

   Before the fragment check, such a union U of n cells of type T becomes

   - the array type T[n] wherever U is written, when no value of type U is
     copied, passed or returned whole.  An array, not a structure holding
     one: the members of these unions are handed to functions as arrays,
     and the address of an array inside a structure would make the region
     that holds it one of bytes, where an array of T keeps cells of T;
   - otherwise the structure [struct { T __p2a_cells[n]; }], which can be
     copied.

   An lvalue through a member selects the cell at its byte offset divided by
   the size of T: the constant part of the path plus each subscript times
   its element's size, all divisible by the size of T.  The address of
   something inside a member, and an array inside one used as a pointer,
   are the address of its first cell, cast to the type the expression had.
   A structure inside a member read or written whole is read or written
   cell by cell.  Pointers of different types share cells of the first
   accessed member's pointer type, through casts.  A brace initialiser of a
   local becomes assignments, and a global's the initialiser of the cells.

   The size and the alignment are U's (n cells of T fill it, and U has the
   alignment of T), so sizeof and the layout of everything that contains U
   are unchanged. *)

open Cil_types

let loc0 = Fileloc.unknown
let unsupported fmt = Format.kasprintf (fun s -> raise (Transform.Unsupported s)) fmt

type cand = {
  cell : typ;
  n : int;
  cells : fieldinfo option;  (** the field of the structure form; None for the array form *)
}

let bytes t = Cil.bitsSizeOf t / 8

let elt_of t =
  match Ast_types.unroll_node t with
  | TArray (elt, _) -> elt
  | _ -> invalid_arg "UnionCells.elt_of"

(* The scalars of type [t] at byte [base], each with the offset that reaches
   it. *)
let rec scalars base path t =
  let here o = UnionShape.append_offset path o in
  match Ast_types.unroll_node t with
  | TInt _ | TEnum _ | TFloat _ | TPtr _ -> [ (path, base) ]
  | TArray (elt, len) ->
      let n = Z.to_int (UnionShape.len_of_array len) in
      if n > UnionShape.leaf_limit then
        unsupported "union: an array of %d elements inside a union is copied whole" n;
      let s = bytes elt in
      List.concat
        (List.init n (fun i -> scalars (base + (i * s)) (here (Index (Cil.integer ~loc:loc0 i, NoOffset))) elt))
  | TComp ci when ci.cstruct ->
      List.concat_map
        (fun fi ->
          let off, _ = Cil.fieldBitsOffset fi in
          scalars (base + (off / 8)) (here (Field (fi, NoOffset))) fi.ftype)
        (Option.value ~default:[] ci.cfields)
  | _ -> unsupported "union: a member of a uniform union holds something that is not a scalar"

let run () =
  let file = Ast.get () in
  let infos = UnionShape.analyse file in
  let cands : (int, cand) Hashtbl.t = Hashtbl.create 8 in
  List.iter
    (fun (i : UnionShape.info) ->
      match (i.shape, i.comp.cfields) with
      | Uniform (cell, n), Some (fi :: _) ->
          let cells =
            if i.whole then
              Some
                { fi with
                  fname = "__p2a_cells";
                  forder = 0;
                  ftype = Cil_const.mk_tarray cell (Some (Cil.integer ~loc:loc0 n));
                  fbitfield = None;
                  falignas = None;
                  fattr = [];
                  faddrof = false;
                  fsize_in_bits = None;
                  foffset_in_bits = None }
            else None
          in
          Hashtbl.replace cands i.comp.ckey { cell; n; cells }
      | _ -> ())
    infos;
  if Hashtbl.length cands = 0 then 0
  else begin
    let cand_of ci = if ci.cstruct then None else Hashtbl.find_opt cands ci.ckey in
    let rec type_has_cand seen t =
      match Ast_types.unroll_node t with
      | TArray (t', _) -> type_has_cand seen t'
      | TComp ci ->
          cand_of ci <> None
          || (not (Hashtbl.mem seen ci.ckey))
             && begin
                  Hashtbl.add seen ci.ckey ();
                  List.exists (fun fi -> type_has_cand seen fi.ftype) (Option.value ~default:[] ci.cfields)
                end
      | _ -> false
    in
    let has_cand t = type_has_cand (Hashtbl.create 4) t in
    let rec split acc = function
      | Field (fi, rest) -> (
          match cand_of fi.fcomp with
          | Some c when not (match c.cells with Some f -> f == fi | None -> false) ->
              Some (List.rev acc, fi, rest, c)
          | _ -> split (`F fi :: acc) rest)
      | Index (e, rest) -> split (`I e :: acc) rest
      | NoOffset -> None
    in
    let rebuild steps last =
      List.fold_right (fun s off -> match s with `F fi -> Field (fi, off) | `I e -> Index (e, off)) steps last
    in
    let long = Cil_const.longType in
    let bin op a b = Cil.new_exp ~loc:loc0 (BinOp (op, a, b, long)) in
    let num k = Cil.kinteger ~loc:loc0 ILong k in
    let cast t e = if Cil_datatype.Typ.equal (Cil.typeOf e) t then e else Cil.new_exp ~loc:e.eloc (CastE (t, e)) in
    (* the path [rest] below member [fi]: the constant byte offset, the
       subscripts with their element sizes, and the type reached *)
    let rec measure t off (c, terms) =
      match off with
      | NoOffset -> (c, List.rev terms, t)
      | Field (g, o) ->
          let b, _ = Cil.fieldBitsOffset g in
          measure g.ftype o (c + (b / 8), terms)
      | Index (e, o) -> (
          let elt = elt_of t in
          let s = bytes elt in
          match Cil.constFoldToInt e with
          | Some z -> measure elt o (c + (s * Z.to_int z), terms)
          | None -> measure elt o (c, (e, s) :: terms))
    in
    (* the lvalue of cell [k] (an expression) of the union at [prefix] *)
    let cell_lval host prefix c k =
      let last = Index (k, NoOffset) in
      (host, rebuild prefix (match c.cells with Some f -> Field (f, last) | None -> last))
    in
    let hit (host, off) =
      match split [] off with
      | None -> None
      | Some (prefix, fi, rest, c) ->
          let cs = bytes c.cell in
          let const, terms, t = measure fi.ftype rest (0, []) in
          assert (const mod cs = 0 && List.for_all (fun (_, s) -> s mod cs = 0) terms);
          let index extra =
            List.fold_left
              (fun acc (e, s) ->
                let e = cast long e in
                bin PlusA acc (if s = cs then e else bin Mult e (num (s / cs))))
              (num ((const + extra) / cs))
              terms
          in
          let index extra =
            match terms with [] -> Cil.integer ~loc:loc0 ((const + extra) / cs) | _ -> index extra
          in
          Some (c, t, fun extra -> cell_lval host prefix c (index extra))
    in
    let mentions off = split [] off <> None in
    let is_scalar t =
      match Ast_types.unroll_node t with TInt _ | TEnum _ | TFloat _ | TPtr _ -> true | _ -> false
    in
    let count = ref 0 in
    let rewrite =
      object (self)
        inherit Visitor.frama_c_inplace

        method private temp name t = Cil.makeTempVar (Option.get self#current_func) ~name t

        method! vexpr e =
          let through e' =
            let found = ref false in
            ignore
              (Visitor.visitFramacExpr
                 (object
                    inherit Visitor.frama_c_inplace
                    method! vlval (_, off) = if mentions off then found := true; Cil.DoChildren
                  end)
                 e');
            !found
          in
          match e.enode with
          | SizeOfE e' when through e' -> Cil.ChangeTo (Cil.new_exp ~loc:e.eloc (SizeOf (Cil.typeOf e')))
          | AlignOfE (e', p) when through e' ->
              Cil.ChangeTo (Cil.new_exp ~loc:e.eloc (AlignOf (Cil.typeOf e', p)))
          | (Lval lv | AddrOf lv | StartOf lv) when hit lv <> None ->
              (* the type the expression has, read before anything changes *)
              let ty = Cil.typeOf e in
              Cil.ChangeDoChildrenPost
                ( e,
                  fun e ->
                    let loc = e.eloc in
                    match e.enode with
                    | Lval lv -> (
                        match hit lv with
                        | Some (c, t, cell) when is_scalar t ->
                            incr count;
                            let r = Cil.new_exp ~loc (Lval (cell 0)) in
                            if Cil_datatype.Typ.equal (UnionShape.norm ty) (UnionShape.norm c.cell) then r
                            else Cil.new_exp ~loc (CastE (ty, r))
                        | Some (c, t, cell) ->
                            incr count;
                            let tmp = self#temp "__p2a_ua" t in
                            List.iter
                              (fun (path, off) ->
                                let lt = Cil.typeOffset t path in
                                let v = Cil.new_exp ~loc (Lval (cell off)) in
                                let v = if Cil_datatype.Typ.equal (UnionShape.norm lt) (UnionShape.norm c.cell) then v else Cil.new_exp ~loc (CastE (lt, v)) in
                                self#queueInstr [ Set ((Var tmp, path), v, loc) ])
                              (scalars 0 NoOffset t);
                            Cil.new_exp ~loc (Lval (Cil.var tmp))
                        | None -> e)
                    | AddrOf lv | StartOf lv -> (
                        match hit lv with
                        | Some (_, _, cell) ->
                            incr count;
                            Cil.new_exp ~loc (CastE (ty, Cil.new_exp ~loc (AddrOf (cell 0))))
                        | None -> e)
                    | _ -> e )
          | _ -> Cil.DoChildren

        method! vinst i =
          let store lv v loc =
            match hit lv with
            | None -> None
            | Some (c, t, cell) ->
                incr count;
                if is_scalar t then
                  let dst = cell 0 in
                  let v =
                    if Cil_datatype.Typ.equal (UnionShape.norm (Cil.typeOf v)) (UnionShape.norm c.cell) then v
                    else Cil.new_exp ~loc (CastE (c.cell, v))
                  in
                  Some [ Set (dst, v, loc) ]
                else
                  let pre, (shost, soff) =
                    match v.enode with
                    | Lval src -> ([], src)
                    | _ ->
                        let tmp = self#temp "__p2a_uv" t in
                        ([ Set (Cil.var tmp, v, loc) ], Cil.var tmp)
                  in
                  Some
                    (pre
                    @ List.map
                        (fun (path, off) ->
                          let leaf = Cil.new_exp ~loc (Lval (shost, UnionShape.append_offset soff path)) in
                          let leaf =
                            if Cil_datatype.Typ.equal (UnionShape.norm (Cil.typeOf leaf)) (UnionShape.norm c.cell) then leaf
                            else Cil.new_exp ~loc (CastE (c.cell, leaf))
                          in
                          Set (cell off, leaf, loc))
                        (scalars 0 NoOffset t))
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
            ignore (Visitor.visitFramacFunction rewrite fd)
        | _ -> ())
      file.globals;
    (* the initialisers of globals: those of the cells.  The scalars the
       initialiser names, at their cells; the other cells are zero. *)
    let rec fix_init ~what init =
      match init with
      | SingleInit _ -> init
      | CompoundInit (t, l) -> (
          match Ast_types.unroll_node t with
          | TComp ci when cand_of ci <> None ->
              let c = Option.get (cand_of ci) in
              let cs = bytes c.cell in
              incr count;
              let given = Hashtbl.create 16 in
              let rec go base init =
                match init with
                | SingleInit e ->
                    if base mod cs <> 0 then unsupported "union: the initialiser of %s" what;
                    Hashtbl.replace given (base / cs) e
                | CompoundInit (t, l) ->
                    List.iter
                      (fun (o, i) ->
                        let off, _ = Cil.bitsOffset t o in
                        go (base + (off / 8)) i)
                      l
              in
              List.iter (fun (o, i) -> match o with
                | Field (_, NoOffset) -> go 0 i
                | _ -> unsupported "union: the initialiser of %s" what) l;
              if c.n > UnionShape.leaf_limit then
                unsupported "union: the initialiser of %s, a union of %d cells" what c.n;
              let arr_t = Cil_const.mk_tarray c.cell (Some (Cil.integer ~loc:loc0 c.n)) in
              let zero = Cil.new_exp ~loc:loc0 (CastE (c.cell, Cil.zero ~loc:loc0)) in
              let entries =
                List.init c.n (fun k ->
                    let e = match Hashtbl.find_opt given k with Some e -> cast c.cell e | None -> zero in
                    (Index (Cil.integer ~loc:loc0 k, NoOffset), SingleInit e))
              in
              let arr = CompoundInit (arr_t, entries) in
              (match c.cells with
               | None -> arr
               | Some f -> CompoundInit (t, [ (Field (f, NoOffset), arr) ]))
          | _ -> CompoundInit (t, List.map (fun (o, i) -> (o, fix_init ~what i)) l))
    in
    List.iter
      (function
        | GVar (v, ii, _) when has_cand v.vtype -> (
            match ii.init with
            | Some (CInit i) -> ii.init <- Some (CInit (fix_init ~what:v.vname i))
            | _ -> ())
        | _ -> ())
      file.globals;
    (* the unions that can be copied become structures of their cells *)
    List.iter
      (function
        | GCompTag (ci, _) -> (
            match cand_of ci with
            | Some { cells = Some f; _ } ->
                ci.cfields <- Some [ f ];
                ci.cstruct <- true
            | _ -> ())
        | _ -> ())
      file.globals;
    (* and the others arrays, wherever their type is written *)
    let is_array ci = match Hashtbl.find_opt cands ci.ckey with Some { cells = None; _ } -> not ci.cstruct | _ -> false in
    let rec map t =
      match t.tnode with
      | TComp ci when is_array ci ->
          let c = Hashtbl.find cands ci.ckey in
          Cil_const.mk_tarray ~tattr:t.tattr c.cell (Some (Cil.integer ~loc:loc0 c.n))
      | TPtr t' ->
          let m = map t' in
          if m == t' then t else Cil_const.mk_tptr ~tattr:t.tattr m
      | TArray (t', len) ->
          let m = map t' in
          if m == t' then t else Cil_const.mk_tarray ~tattr:t.tattr m len
      | TFun (r, args, va) ->
          let r' = map r in
          let changed = ref (r' != r) in
          let args' =
            Option.map
              (List.map (fun (n, t, a) ->
                   let m = map t in
                   if m != t then changed := true;
                   (n, m, a)))
              args
          in
          if !changed then Cil_const.mk_tfun ~tattr:t.tattr r' args' va else t
      | _ -> t
    in
    let any_array = Hashtbl.fold (fun _ c acc -> acc || c.cells = None) cands false in
    if any_array then begin
      let fix_var (v : varinfo) =
        let m = map v.vtype in
        if m != v.vtype then Cil.update_var_type v m
      in
      List.iter
        (function
          | GType (ti, _) -> ti.ttype <- map ti.ttype
          | GCompTag (ci, _) -> Option.iter (List.iter (fun fi -> fi.ftype <- map fi.ftype)) ci.cfields
          | GVar (v, _, _) | GVarDecl (v, _) | GFunDecl (_, v, _) -> fix_var v
          | GFun (fd, _) ->
              fix_var fd.svar;
              List.iter fix_var fd.sformals;
              List.iter fix_var fd.slocals
          | _ -> ())
        file.globals;
      let types =
        object
          inherit Visitor.frama_c_inplace

          method! vtype t =
            let m = map t in
            if m != t then Cil.ChangeTo m else Cil.DoChildren
        end
      in
      Visitor.visitFramacFileSameGlobals types file;
      file.globals <-
        List.filter
          (function GCompTag (ci, _) | GCompTagDecl (ci, _) -> not (is_array ci) | _ -> true)
          file.globals
    end;
    List.iter
      (function
        | GFun (fd, _) ->
            Cfg.clearCFGinfo ~clear_id:false fd;
            Cfg.cfgFun fd
        | _ -> ())
      file.globals;
    Fragment.mark_ast_changed ();
    max !count 1
  end
