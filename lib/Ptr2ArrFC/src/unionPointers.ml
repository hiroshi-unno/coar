(* Unions through which a pointer's bytes are read at another type:
   [union { void *p; long l; }], a pointer over an array of characters, a
   structure with a pointer over one with integers at the same place.
   Reading the other member observes the address the pointer holds, which
   is what a cast of the pointer to an integer does; and the translation
   shortens a pointer to an index, which would move the members that follow
   one.

   Before the other union passes, every data-pointer field among the leaves
   of the accessed members of such a union (UnionShape refuses it as not
   pointer-clean) is given the unsigned integer type of a pointer's width,
   and so is every array of pointers there, element by element.  A read of
   such a field becomes the cast of the integer to the pointer type the
   field had, and a write the cast of the pointer to the integer; the
   address of one keeps the type it had, through a cast.  The union is then
   one of integers, with the layout of the input's, and the casts are
   ordinary casts between integers and pointers: NumberPointers admits them
   or not (pointers that are numbers, or the address model, under which the
   integer holds the address and the regions the pointers point into are
   given numeric addresses), and the fragment check refuses them as it does
   every such cast when it does not.

   GCC keeps the bits of a pointer converted to an integer of its width and
   back (C11 6.3.2.3p5-6 leaves both implementation-defined), so storing a
   pointer through the cast and reading it back through the cast is the
   pointer, and reading the integer member is reading those bits, as the
   union's other member did.

   A field retyped may belong to a structure that is also used outside the
   union: every access to it goes through the same casts, wherever it is. *)

open Cil_types

let loc0 = Fileloc.unknown

let is_data_ptr t = Ast_types.is_ptr t && not (Ast_types.is_fun_ptr t)

(* Pointers, and arrays of them. *)
let rec pointer_shaped t =
  match Ast_types.unroll_node t with
  | TPtr _ -> is_data_ptr t
  | TArray (t', _) -> pointer_shaped t'
  | _ -> false

let run () =
  let file = Ast.get () in
  let infos = UnionShape.analyse ~bits_allowed:false file in
  let unclean =
    List.filter
      (fun (i : UnionShape.info) ->
        match i.shape with
        | Refused why -> String.length why >= 16 && String.sub why 0 16 = "int-pointer-cast"
        | _ -> false)
      infos
  in
  if unclean = [] then 0
  else begin
    let accessed = Hashtbl.create 8 in
    List.iter (fun (i : UnionShape.info) -> Hashtbl.replace accessed i.comp.ckey i.accessed) infos;
    (* the fields to retype, by composite key and name *)
    let fields : (int * string, unit) Hashtbl.t = Hashtbl.create 16 in
    let seen = Hashtbl.create 8 in
    let rec scan t =
      match Ast_types.unroll_node t with
      | TArray (t', _) -> scan t'
      | TComp ci when not (Hashtbl.mem seen ci.ckey) ->
          Hashtbl.add seen ci.ckey ();
          let fs = Option.value ~default:[] ci.cfields in
          let fs =
            if ci.cstruct then fs
            else List.filter (fun fi -> List.memq fi (Option.value ~default:[] (Hashtbl.find_opt accessed ci.ckey))) fs
          in
          List.iter
            (fun fi ->
              if pointer_shaped fi.ftype then Hashtbl.replace fields (ci.ckey, fi.fname) () else scan fi.ftype)
            fs
      | _ -> ()
    in
    List.iter (fun (i : UnionShape.info) -> scan (Cil_const.mk_tcomp i.comp)) unclean;
    if Hashtbl.length fields = 0 then 0
    else begin
      let uintptr =
        if Cil.bitsSizeOf Cil_const.voidPtrType = Cil.bitsSizeOf Cil_const.ulongType then Cil_const.ulongType
        else if Cil.bitsSizeOf Cil_const.voidPtrType = Cil.bitsSizeOf Cil_const.uintType then Cil_const.uintType
        else Cil_const.ulongLongType
      in
      let retyped fi = Hashtbl.mem fields (fi.fcomp.ckey, fi.fname) in
      (* does the path end inside a retyped field (after it, subscripts only)? *)
      let rec ends = function
        | NoOffset -> false
        | Index (_, o) -> ends o
        | Field (fi, o) ->
            let rec only_indices = function NoOffset -> true | Index (_, o) -> only_indices o | Field _ -> false in
            (retyped fi && only_indices o) || ends o
      in
      let count = ref 0 in
      let cast t e = Cil.new_exp ~loc:e.eloc (CastE (t, e)) in
      let rec fix_init under t init =
        match init with
        | SingleInit e ->
            if under && is_data_ptr t then begin
              incr count;
              SingleInit (cast uintptr e)
            end
            else init
        | CompoundInit (ct, l) ->
            CompoundInit
              ( ct,
                List.map
                  (fun (o, i) ->
                    let under' = match o with Field (fi, _) -> retyped fi | _ -> under in
                    (o, fix_init under' (Cil.typeOffset ct o) i))
                  l )
      in
      let rewrite =
        object (self)
          inherit Visitor.frama_c_inplace

          method! vexpr e =
            match e.enode with
            | Lval ((_, off) as lv) when ends off && is_data_ptr (Cil.typeOfLval lv) ->
                let ty = Cil.typeOf e in
                incr count;
                Cil.ChangeDoChildrenPost (e, fun e -> cast ty e)
            | (AddrOf (_, off) | StartOf (_, off)) when ends off ->
                let ty = Cil.typeOf e in
                Cil.ChangeDoChildrenPost (e, fun e -> cast ty e)
            | _ -> Cil.DoChildren

          method! vinst i =
            match i with
            | Set (((_, off) as lv), _, _) when ends off && is_data_ptr (Cil.typeOfLval lv) ->
                incr count;
                Cil.ChangeDoChildrenPost
                  ([ i ], function [ Set (lv, v, loc) ] -> [ Set (lv, cast uintptr v, loc) ] | l -> l)
            | Call (Some ((_, off) as lv), _, _, _) when ends off && is_data_ptr (Cil.typeOfLval lv) ->
                incr count;
                let ty = Cil.typeOfLval lv in
                Cil.ChangeDoChildrenPost
                  ( [ i ],
                    function
                    | [ Call (Some lv, f, args, loc) ] ->
                        let tmp = Cil.makeTempVar (Option.get self#current_func) ~name:"__p2a_up" ty in
                        [ Call (Some (Cil.var tmp), f, args, loc);
                          Set (lv, cast uintptr (Cil.new_exp ~loc (Lval (Cil.var tmp))), loc) ]
                    | l -> l )
            | Local_init (v, AssignInit init, loc) ->
                let init' = fix_init false v.vtype init in
                Cil.ChangeDoChildrenPost ([ Local_init (v, AssignInit init', loc) ], Fun.id)
            | _ -> Cil.DoChildren
        end
      in
      List.iter
        (function
          | GFun (fd, _) -> ignore (Visitor.visitFramacFunction rewrite fd)
          | GVar (v, ii, _) -> (
              match ii.init with
              | Some (CInit i) -> ii.init <- Some (CInit (fix_init false v.vtype i))
              | _ -> ())
          | _ -> ())
        file.globals;
      (* the fields take the integer type *)
      let rec map t =
        match Ast_types.unroll_node t with
        | TArray (t', len) -> Cil_const.mk_tarray (map t') len
        | _ -> uintptr
      in
      List.iter
        (function
          | GCompTag (ci, _) ->
              Option.iter
                (List.iter (fun fi ->
                     if retyped fi then begin
                       fi.ftype <- map fi.ftype;
                       fi.fsize_in_bits <- None;
                       fi.foffset_in_bits <- None
                     end))
                ci.cfields
          | _ -> ())
        file.globals;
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
  end
