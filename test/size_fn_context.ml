(* The known-function context check of an SMT-LIB pCSP input accepts the
   size functions the problem builder generates exactly when they are total
   in every model of the theory: an inductive datatype's (recursion through
   datatype-sorted selectors only, on finite terms) and a declared sort's
   (the constant 0), whatever the element sorts of a parametric instance are.
   A codatatype's generated size is not total and stays refused, and so does
   a user definition, even one spelled like a generated size function, unless
   its own totality proof succeeds. *)
open Core
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check label cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

(* The reader publishes datatypes and definitions process-globally; give each
   load the same initial environments and return the loaded problem's fenv
   with the environment the check reads. *)
let initial_dtenv = get_dtenv ()
let initial_fenv = get_fenv ()

let load path =
  set_dtenv initial_dtenv;
  set_fenv initial_fenv;
  PCSP.Problem.fenv_of
    (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true path)

let with_text text f =
  let path = Filename_unix.temp_file "size_fn_context" ".smt2" in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove path)
    ~f:(fun () ->
      Out_channel.write_all path ~data:text;
      f path)

let total fenv = Z3Smt.Z3interface.has_total_defining_context ~id:None fenv
let size_of_x = Ast.Ident.Tvar "SizeOf_X"

let () =
  (* A parametric list over a declared sort: the fenv holds only the declared
     sort's generated size, which was refused before. *)
  let fenv = load "benchmarks/CHC/ADTs/list_x_append_base_5.smt2" in
  check "declared sort size present" (Map.Poly.mem fenv size_of_x);
  check "parametric list over declared sort admitted" (total fenv);
  let fenv = load "benchmarks/CHC/simple/declare_sort_list_length_sat.smt2" in
  check "declared sort list length admitted" (total fenv);
  (* A monomorphic datatype with an array-sorted field: its size recurses
     through no field and was already admitted. *)
  let fenv = load "benchmarks/CHC/simple/array_in_tuple_exists_sat.smt2" in
  check "monomorphic datatype has a size" (not (Map.Poly.is_empty fenv));
  check "monomorphic datatype admitted" (total fenv);
  (* A monomorphic list instance as its own entry, over a declared sort. *)
  with_text
    "(set-logic HORN)\n\
     (declare-sort X 0)\n\
     (declare-datatypes ((LX 0)) (((nilx) (consx (hdx X) (tlx LX)))))\n\
     (declare-fun p (LX) Bool)\n\
     (assert (forall ((l LX)) (p l)))\n\
     (check-sat)\n"
    (fun path ->
      let fenv = load path in
      check "monomorphic list over declared sort has its size"
        (Map.Poly.mem fenv (Ast.Ident.Tvar "SizeOf_LX"));
      check "monomorphic list over declared sort admitted" (total fenv));
  (* An inconsistent user definition beside a declared sort. *)
  let fenv =
    load "benchmarks/CHC/simple/declare_sort_recursive_unused_self_neg_unsat.smt2"
  in
  check "self-negating user definition refused" (not (total fenv));
  (* A user definition spelled like the declared sort's size but recursive
     without a decreasing measure: judged as a user definition, refused. *)
  let fenv = load "benchmarks/CHC/ADTs/list_x_append_base_5.smt2" in
  let x = Ast.Ident.Tvar "x" in
  let spoof_body =
    T_int.mk_add
      (Term.mk_fvar_app size_of_x [ T_dt.SUS ("X", []) ] T_int.SInt
         [ Term.mk_var x (T_dt.SUS ("X", [])) ])
      (T_int.one ())
  in
  let spoofed =
    Map.Poly.set fenv ~key:size_of_x
      ~data:([ (x, T_dt.SUS ("X", [])) ], T_int.SInt, spoof_body, true,
             Formula.mk_true ())
  in
  check "spoofed size definition refused" (not (total spoofed));
  (* A codatatype's generated size has no solution on a cyclic value, so it
     stays excluded. *)
  with_text
    "(set-logic HORN)\n\
     (declare-codatatypes ((Stream 0)) (((scons (shd Int) (stl Stream)))))\n\
     (declare-fun p (Stream) Bool)\n\
     (assert (forall ((s Stream)) (p s)))\n\
     (check-sat)\n"
    (fun path ->
      let fenv = load path in
      check "codatatype size generated"
        (Map.Poly.mem fenv (Ast.Ident.Tvar "SizeOf_Stream"));
      check "codatatype size refused" (not (total fenv)));
  printf "size_fn_context: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
