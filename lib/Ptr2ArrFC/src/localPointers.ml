(* Local pointers that only ever point to one local variable of their
   function, dereferenced directly: [int *p = &x; *p = 1; ... *p] becomes
   [x = 1; ... x].  The variable then has its address taken no more (unless
   elsewhere) and stays a variable of the output, in no region: a region's
   array is a global, whose every access is a step of the direct
   translation's concurrent product, where a local is the thread's own.

   A local pointer p (not a parameter, not a global, its address never
   taken) qualifies when every write of it is an assignment or initialiser of
   one and the same address [&x off] (or [x off], an array, its first
   element), and every read of it is the host of a dereference [*p off'],
   with no cast.  The address names a local of the same function declared in
   its outermost block, or a parameter, with constant indices, and the type
   it points to is p's pointee type.  Each dereference becomes [x off off'];
   each write of p becomes a skip.

   Why the meaning does not change, for an execution without undefined
   behaviour (the normal mode's premise): when a dereference of p is
   evaluated, p holds the value its last write stored (a read before any
   write is of an indeterminate pointer, undefined), which is the address of
   [x off] in the current activation (x lives until the function returns,
   being declared in its outermost block, and p is a local of the same
   activation); the indices of [off] are constants, so the address denotes
   the same object whenever it is evaluated; and the types agree, so the
   dereference reads or writes [x off off'] as the input does.  p is read
   nowhere else, so its writes are dead once the dereferences no longer read
   it.

   Applied in the normal mode only, without --uninit: in a safety mode the
   bounds a dereference is checked against are the whole block's, where a
   direct subscript is checked against its array's.

   Contract: [run ()] rewrites the current project in place and returns the
   number of pointers whose dereferences it replaced. *)

open Cil_types

let norm = TypeNorm.normal

let constant_offset off =
  let rec go = function
    | NoOffset -> true
    | Field (_, o) -> go o
    | Index (e, o) -> Cil.constFoldToInt e <> None && go o
  in
  go off

let is_volatile vi = Ast_types.is_volatile vi.vtype

(* The object an initialiser or assigned value addresses, as a left value:
   [&x off] or the first element of an array [x off]. *)
let target fd e =
  let local x = List.memq x fd.sbody.blocals || List.memq x fd.sformals in
  match e.enode with
  | AddrOf ((Var x, off) as lv) when local x && (not (is_volatile x)) && constant_offset off -> Some lv
  | StartOf (Var x, off) when local x && (not (is_volatile x)) && constant_offset off ->
      Some (Var x, Cil.addOffset (Index (Cil.zero ~loc:e.eloc, NoOffset)) off)
  | _ -> None

type candidate = {
  mutable tgt : lval option;
  mutable ok : bool;
  mutable reads : int;  (** occurrences of [p] as a value *)
  mutable derefs : int;  (** of which, hosts of a dereference *)
}

let rewrite_function fd =
  let cands = Hashtbl.create 8 in
  List.iter
    (fun p ->
      if Ast_types.is_ptr p.vtype && (not p.vglob) && not (is_volatile p) then
        Hashtbl.replace cands p.vid { tgt = None; ok = true; reads = 0; derefs = 0 })
    fd.slocals;
  if Hashtbl.length cands = 0 then 0
  else begin
    let pointee p = match Ast_types.unroll_node p.vtype with TPtr t -> Some t | _ -> None in
    let write p e =
      match Hashtbl.find_opt cands p.vid with
      | None -> ()
      | Some c -> (
          match (target fd e, pointee p) with
          | Some lv, Some t when Cil_datatype.Typ.equal (norm (Cil.typeOfLval lv)) (norm t) -> (
              match c.tgt with
              | None -> c.tgt <- Some lv
              | Some lv' -> if not (Cil_datatype.LvalStructEq.equal lv lv') then c.ok <- false)
          | _ -> c.ok <- false)
    in
    let spoil p = match Hashtbl.find_opt cands p.vid with Some c -> c.ok <- false | None -> () in
    let scan =
      object
        inherit Visitor.frama_c_inplace

        method! vinst i =
          (match i with
           | Set ((Var p, NoOffset), e, _) -> write p e
           | Set ((Var p, _), _, _) -> spoil p
           | Local_init (p, AssignInit (SingleInit e), _) -> write p e
           | Local_init (p, _, _) -> spoil p
           | Call (Some (Var p, _), _, _, _) -> spoil p
           | _ -> ());
          Cil.DoChildren

        method! vlval lv =
          (match lv with
           | Mem { enode = Lval (Var p, NoOffset); _ }, _ -> (
               match Hashtbl.find_opt cands p.vid with Some c -> c.derefs <- c.derefs + 1 | None -> ())
           | _ -> ());
          Cil.DoChildren

        method! vexpr e =
          (match e.enode with
           | Lval (Var p, NoOffset) -> (
               match Hashtbl.find_opt cands p.vid with Some c -> c.reads <- c.reads + 1 | None -> ())
           | AddrOf (Var p, _) | StartOf (Var p, _) -> spoil p
           | _ -> ());
          Cil.DoChildren
      end
    in
    ignore (Visitor.visitFramacFunction scan fd);
    let chosen = Hashtbl.create 8 in
    Hashtbl.iter
      (fun vid c ->
        match c.tgt with
        | Some lv when c.ok && c.reads = c.derefs && c.derefs > 0 -> Hashtbl.replace chosen vid lv
        | _ -> ())
      cands;
    if Hashtbl.length chosen = 0 then 0
    else begin
      let replace =
        object
          inherit Visitor.frama_c_inplace

          method! vlval lv =
            match lv with
            | Mem { enode = Lval (Var p, NoOffset); _ }, off when Hashtbl.mem chosen p.vid ->
                let tgt =
                  (* a fresh copy, so that no expression is shared *)
                  match (Cil.copy_exp (Cil.new_exp ~loc:Fileloc.unknown (Lval (Hashtbl.find chosen p.vid)))).enode with
                  | Lval lv -> lv
                  | _ -> assert false
                in
                Cil.ChangeDoChildrenPost (Cil.addOffsetLval off tgt, fun lv -> lv)
            | _ -> Cil.DoChildren

          method! vinst i =
            match i with
            | Set ((Var p, NoOffset), _, loc) when Hashtbl.mem chosen p.vid -> Cil.ChangeTo [ Skip loc ]
            | Local_init (p, _, loc) when Hashtbl.mem chosen p.vid ->
                p.vdefined <- false;
                Cil.ChangeTo [ Skip loc ]
            | _ -> Cil.DoChildren
        end
      in
      ignore (Visitor.visitFramacFunction replace fd);
      Cfg.clearCFGinfo ~clear_id:false fd;
      Cfg.cfgFun fd;
      Hashtbl.length chosen
    end
  end

let run () =
  let file = Ast.get () in
  let n =
    List.fold_left
      (fun acc g -> match g with GFun (fd, _) -> acc + rewrite_function fd | _ -> acc)
      0 file.globals
  in
  if n > 0 then Fragment.mark_ast_changed ();
  n
