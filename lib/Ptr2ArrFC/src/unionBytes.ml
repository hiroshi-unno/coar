(* Unions kept in bytes: the unions UnionFold, UnionCells and UnionBits leave
   (UnionShape's shape [Bytes]).  Reading a member of another type than the
   one written reinterprets bytes, which is what a byte region does with
   every access: an object whose type contains such a union is kept in a
   byte region (the transformation makes every variable of such a type an
   object, and a region that holds one a byte region), where a member of the
   union is the bytes at the union's own position (every member starts at
   its beginning) read or written at the member's type.

   What a byte region cannot hold is a value in transit: a union copied by
   an assignment, passed to a function or returned from one would be a
   temporary of the union's type, outside every region.  This pass, before
   the fragment check, leaves no such value in the program.  For every type
   T that contains a union kept in bytes (in a structure or an array, not
   behind a pointer):

   - a parameter of type T becomes a pointer to T, from which the function
     copies its own variable on entry, and each call passes the address of
     the argument (the callee reads it once, before anything else runs, so
     this is the copy the call made);
   - a function returning T takes a pointer to where the result goes as a
     last parameter and returns nothing; a call passes the address of what
     received the result, or of a new local when nothing did;
   - an assignment of a T, and a local initialised with one, becomes
     memcpy over sizeof(T) bytes between the two objects, which the
     transformation models with the shadows of the pointers copied.  C's
     assignment of a union copies its bytes, so this is the same copy; the
     two never overlap partially (an assignment between overlapping
     objects that are not the same one is undefined, C11 6.5.16.1p3), and
     an assignment of an object to itself is left out;
   - a brace initialiser of a local of type T becomes assignments.

   An undefined function with a T among its parameters or as its result is
   refused. *)

open Cil_types

let loc0 = Fileloc.unknown
let unsupported fmt = Format.kasprintf (fun s -> raise (Transform.Unsupported s)) fmt

let run () =
  let file = Ast.get () in
  let infos = UnionShape.analyse ~bits_allowed:false file in
  Hashtbl.reset Fragment.byte_unions;
  Hashtbl.reset Fragment.refused_unions;
  List.iter
    (fun (i : UnionShape.info) ->
      match i.shape with
      | Refused why -> Hashtbl.replace Fragment.refused_unions i.comp.ckey why
      | _ -> Hashtbl.replace Fragment.byte_unions i.comp.ckey ())
    infos;
  (* a union with no member, or declared and never defined, has nothing to
     read at another type: it is kept as the others are *)
  (let opaque = Pthread.opaque_comps file in
   List.iter
     (function
       | GCompTag (ci, _) | GCompTagDecl (ci, _) ->
           if (not ci.cstruct)
              && (not (Hashtbl.mem opaque ci.ckey))
              && not (Hashtbl.mem Fragment.refused_unions ci.ckey)
           then Hashtbl.replace Fragment.byte_unions ci.ckey ()
       | _ -> ())
     file.globals);
  if Hashtbl.length Fragment.byte_unions = 0 then 0
  else begin
    let has = Fragment.holds_byte_union in
    let count = ref 0 in
    let void_ptr = Cil_const.voidPtrType in
    let memcpy =
      lazy
        (match LibModels.find_function file "memcpy" with
         | Some vi -> vi
         | None ->
             let cvp = Cil_const.mk_tptr (Cil_const.mk_tvoid ~tattr:[ ("const", []) ] ()) in
             let t =
               Cil_const.mk_tfun void_ptr
                 (Some [ ("dest", void_ptr, []); ("src", cvp, []); ("n", Machine.sizeof_type (), []) ])
                 false
             in
             let vi = Cil.makeGlobalVar "memcpy" t in
             Cil.setFormalsDecl vi t;
             Globals.Functions.replace_by_declaration (Cil.empty_funspec ()) vi loc0;
             file.globals <-
               Defunc.insert_before_functions [ GFunDecl (Cil.empty_funspec (), vi, loc0) ] file.globals;
             vi)
    in
    let same_lval a b = Cil_datatype.LvalStructEq.equal a b in
    let copy ~loc dst src =
      if same_lval dst src then []
      else begin
        incr count;
        let t = Cil.typeOfLval dst in
        let addr lv = Cil.mkCast ~newt:void_ptr (Cil.mkAddrOf ~loc lv) in
        [ Call (None, Var (Lazy.force memcpy), [ addr dst; addr src; Cil.new_exp ~loc (SizeOf t) ], loc) ]
      end
    in
    (* the functions whose parameters or result change: the indices of the
       parameters passed by address, and whether the result is *)
    let changed : (int, int list * bool) Hashtbl.t = Hashtbl.create 8 in
    let signature (f : varinfo) =
      match Ast_types.unroll_node f.vtype with
      | TFun (r, args, _) ->
          let ps =
            List.filter_map Fun.id
              (List.mapi (fun i (_, t, _) -> if has t then Some i else None) (Option.value ~default:[] args))
          in
          (ps, has r)
      | _ -> ([], false)
    in
    List.iter
      (function
        | GFun (fd, _) ->
            let ps, ret = signature fd.svar in
            if ps <> [] || ret then Hashtbl.replace changed fd.svar.vid (ps, ret)
        | _ -> ())
      file.globals;
    (* the definitions *)
    List.iter
      (function
        | GFun (fd, loc) when Hashtbl.mem changed fd.svar.vid ->
            let ps, ret = Hashtbl.find changed fd.svar.vid in
            if (match Ast_types.unroll_node fd.svar.vtype with TFun (_, _, va) -> va | _ -> false) then
              unsupported "union: the variadic function %s takes or returns a union kept in bytes" fd.svar.vname;
            let entry = ref [] and moved = ref [] in
            let formals =
              List.mapi
                (fun i (v : varinfo) ->
                  if List.mem i ps then begin
                    let p =
                      Cil.makeVarinfo ~source:false ~temp:false false true (v.vname ^ "__p2a_ref")
                        (Cil_const.mk_tptr v.vtype)
                    in
                    (* the parameter becomes a local, filled from the pointer *)
                    v.vformal <- false;
                    v.vdefined <- false;
                    fd.slocals <- v :: fd.slocals;
                    moved := v :: !moved;
                    entry := !entry @ copy ~loc (Cil.var v) (Mem (Cil.evar ~loc p), NoOffset);
                    p
                  end
                  else v)
                fd.sformals
            in
            let out =
              if ret then
                Some
                  (Cil.makeVarinfo ~source:false ~temp:false false true "__p2a_ret"
                     (Cil_const.mk_tptr (Cil.getReturnType fd.svar.vtype)))
              else None
            in
            Cil.setFormals fd (formals @ Option.to_list out);
            Option.iter
              (fun (o : varinfo) ->
                Cil.setReturnType fd Cil_const.voidType;
                let returns =
                  object
                    inherit Visitor.frama_c_inplace

                    method! vstmt s =
                      match s.skind with
                      | Return (Some e, rloc) -> (
                          match e.enode with
                          | Lval src ->
                              let pre = copy ~loc:rloc (Mem (Cil.evar ~loc:rloc o), NoOffset) src in
                              s.skind <-
                                Block
                                  (Cil.mkBlockNonScoping
                                     (List.map (Cil.mkStmtOneInstr ~valid_sid:true) pre
                                     @ [ Cil.mkStmt ~valid_sid:true (Return (None, rloc)) ]));
                              Cil.SkipChildren
                          | _ -> unsupported "union: %s returns a union that is not held in a variable" fd.svar.vname)
                      | _ -> Cil.DoChildren
                  end
                in
                ignore (Visitor.visitFramacFunction returns fd))
              out;
            (* the copies of the parameters, first in the body *)
            fd.sbody.bstmts <- List.map (Cil.mkStmtOneInstr ~valid_sid:true) !entry @ fd.sbody.bstmts;
            fd.sbody.blocals <- !moved @ fd.sbody.blocals
        | _ -> ())
      file.globals;
    (* the calls, the assignments and the initialisers *)
    let rewrite =
      object (self)
        inherit Visitor.frama_c_inplace

        method private call ret (f : varinfo) args loc =
          let ps, out =
            match Hashtbl.find_opt changed f.vid with
            | Some c -> c
            | None ->
                let ps, r = signature f in
                if ps <> [] || r then
                  unsupported
                    "union: %a: the undefined function %s takes or returns a union kept in bytes"
                    Fileloc.pretty loc f.vname;
                ([], false)
          in
          if ps = [] && not out then None
          else begin
            incr count;
            let args =
              List.mapi
                (fun i (a : exp) ->
                  if List.mem i ps then
                    match a.enode with
                    | Lval lv -> Cil.mkAddrOf ~loc lv
                    | _ -> unsupported "union: %a: an argument that is a union not held in a variable" Fileloc.pretty loc
                  else a)
                args
            in
            if out then begin
              let dst =
                match ret with
                | Some lv -> lv
                | None ->
                    Cil.var
                      (Cil.makeTempVar (Option.get self#current_func) ~name:"__p2a_ur"
                         (Cil.getReturnType f.vtype))
              in
              Some [ Call (None, Var f, args @ [ Cil.mkAddrOf ~loc dst ], loc) ]
            end
            else Some [ Call (ret, Var f, args, loc) ]
          end

        method! vinst i =
          match i with
          | Call (ret, Var f, args, loc) -> (
              match self#call ret f args loc with Some l -> Cil.ChangeTo l | None -> Cil.SkipChildren)
          | Local_init (v, ConsInit (f, args, Plain_func), loc) -> (
              match self#call (Some (Cil.var v)) f args loc with
              | Some l ->
                  v.vdefined <- false;
                  Cil.ChangeTo l
              | None -> Cil.SkipChildren)
          | Set (lv, e, loc) when has (Cil.typeOfLval lv) -> (
              match e.enode with
              | Lval src -> Cil.ChangeTo (copy ~loc lv src)
              | _ -> unsupported "union: %a: a union assigned from something not held in a variable" Fileloc.pretty loc)
          | Local_init (v, AssignInit (SingleInit e), loc) when has v.vtype -> (
              match e.enode with
              | Lval src ->
                  v.vdefined <- false;
                  Cil.ChangeTo (copy ~loc (Cil.var v) src)
              | _ -> unsupported "union: %a: a union initialised from something not held in a variable" Fileloc.pretty loc)
          | _ -> Cil.SkipChildren
      end
    in
    List.iter
      (function
        | GFun (fd, _) ->
            UnionShape.explode_local_inits ~has fd;
            ignore (Visitor.visitFramacFunction rewrite fd);
            Cfg.clearCFGinfo ~clear_id:false fd;
            Cfg.cfgFun fd
        | _ -> ())
      file.globals;
    Fragment.mark_ast_changed ();
    max !count 1
  end
