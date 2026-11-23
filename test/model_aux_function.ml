(* Does the Z3 model reader return values that denote the model's values when
   the model interprets an array through an auxiliary function?

   Model-based quantifier instantiation writes an array value as
     x0 = lambda i. ite (k!18 i = 1235) ... (ite (k!18 i = 1236) ... ...)
   with a separate [define-fun k!18 ((x Int)) Int ...] that the solver invented
   and interprets in the same model.  A reader that decodes the constant's
   interpretation on its own, discarding every interpretation of arity greater
   than zero, returns a lambda whose body applies [k!18] as a free function
   symbol: a term that no longer denotes the model's array, and a
   function-sorted name nothing downstream can bind or look up.

   Three properties are held, on queries built here rather than read from a
   benchmark, because what is tested is the value a run builds from a solver
   model and no input file states it:
   1. no decoded value applies a free function symbol;
   2. the decoded array agrees with the model at a set of indices spanning
      every region the auxiliary function distinguishes -- the soundness claim,
      compared against [Z3.Model.eval] of [select x0 i];
   3. a model with no auxiliary function decodes exactly as the plain decoding
      of each constant's interpretation does, so the repair changes nothing
      where there is nothing to repair.

   The second query adds [forall i. select x0 i = f i] for a declared [f].  Z3
   then writes [x0 = (_ as-array k!10)], where the default of [k!10]'s
   interpretation applies a second auxiliary function [k!12] to [k!10]'s own
   argument.  Expanding that [as-array] into a constant array over the default
   leaves the argument as a bound variable with no binder, decoding fails, and
   the constant silently disappears from the decoded model; properties 1 and 2
   are held for it too, with presence of [x0] part of property 2.

   The first query is a validation query whose model, under Z3 4.15.2 with the
   default parameters, carries the projection function; if a later Z3 stops
   producing one, check 0 below reports it rather than passing vacuously.  The
   same holds for the second query's [as-array] shape (check 4). *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let violations = ref 0

let check name b =
  if b then incr ok
  else (
    incr violations;
    printf "VIOLATION: %s\n" name)

let mbqi_query =
  "(declare-const x0 (Array Int Int))\n\
   (declare-const x1 (Array Int Int))\n\
   (declare-const x2 Int)\n\
   (declare-const x3 Int)\n\
   (assert (= 0 (- (select x0 x3) (select x1 (+ x2 x3)))))\n\
   (assert (> 0 (- (- 1) x3)))\n\
   (assert (exists ((t2 Int) (t1 Int)) (and (not (= (select x0 t1) (select x1 \
   t2))) (< 0 (select x0 t1)) (< t2 (+ 1 x3)) (or (< x2 (select x1 t2)) (= t1 \
   t2)))))\n\
   (assert (forall ((t8 Int) (t7 Int)) (or (= (select x0 t7) (select x1 t8)) \
   (>= 0 (select x0 t7)) (>= t8 x3) (and (>= x2 (select x1 t8)) (not (= t7 \
   t8))))))\n"

(* the same query with [x0] constrained to be the graph of a declared function *)
let as_array_query =
  "(declare-fun f (Int) Int)\n" ^ mbqi_query
  ^ "(assert (forall ((i Int)) (= (select x0 i) (f i))))\n"

(* quantifier-free: the model is stores over a constant array and integers *)
let plain_query =
  "(declare-const a (Array Int Int))\n\
   (declare-const y Int)\n\
   (declare-const b Bool)\n\
   (assert (= (select a 3) 7))\n\
   (assert (= (select a 5) (+ y 1)))\n\
   (assert (> y 2))\n\
   (assert b)\n"

let solve ctx src =
  let fmls = Z3.SMT.parse_smtlib2_string ctx src [] [] [] [] in
  let solver = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add solver (Z3.AST.ASTVector.to_expr_list fmls);
  match Z3.Solver.check solver [] with
  | Z3.Solver.SATISFIABLE -> Z3.Solver.get_model solver
  | _ -> None

(* Does the model interpret a function of arity at least one? *)
let has_function_interp model =
  not (List.is_empty (Z3.Model.get_func_decls model))

let decoded ctx model =
  List.filter_map (Z3Smt.Z3interface.decode_model ctx Set.Poly.empty model)
    ~f:(fun ((x, _), v) -> Option.map v ~f:(fun t -> (Ident.name_of_tvar x, t)))

(* The value of array term [arr] at integer [i], evaluated by this tree's own
   evaluator: a lambda is applied by substitution, anything else is read by a
   [select].  Raises when the term applies a symbol the evaluator cannot
   interpret, which is itself a failure of property 2. *)
let value_at arr i =
  let idx = T_int.mk_int (Z.of_int i) in
  match arr with
  | Term.FunApp (T_array.ALambda ((x, _), _), [ body ], _) ->
      Evaluator.eval_term @@ Term.subst (Map.Poly.singleton x idx) body
  | _ -> Evaluator.eval_term @@ T_array.mk_select T_int.SInt T_int.SInt arr idx

let model_value_at ctx model name i =
  let arr =
    Z3.Z3Array.mk_const_s ctx name
      (Z3.Arithmetic.Integer.mk_sort ctx)
      (Z3.Arithmetic.Integer.mk_sort ctx)
  in
  let sel =
    Z3.Z3Array.mk_select ctx arr (Z3.Arithmetic.Integer.mk_numeral_i ctx i)
  in
  Z3.Model.eval model sel true
  |> Option.value_exn |> Z3.Arithmetic.Integer.numeral_to_string |> Z.of_string

(* Properties 1 and 2 on [model]: no decoded value applies a free function
   symbol, and [x0] and [x1] are decoded and agree with the model at
   [indices]. *)
let properties_1_2 ctx model ~label ~indices =
  let values = decoded ctx model in
  List.iter values ~f:(fun (x, t) ->
      check
        (sprintf "%s1: %s = %s applies no free function symbol" label x
           (Term.str_of t))
        (Set.is_empty (Term.fvar_apps_of t)));
  List.iter [ "x0"; "x1" ] ~f:(fun x ->
      match List.Assoc.find values x ~equal:String.equal with
      | None -> check (sprintf "%s2: %s is decoded" label x) false
      | Some t ->
          List.iter indices ~f:(fun i ->
              let expected = model_value_at ctx model x i in
              let got =
                try Some (Value.int_of (value_at t i))
                with e when not (Common.Timer.is_async e) -> None
              in
              check
                (sprintf "%s2: %s[%d] = %s, decoded %s" label x i
                   (Z.to_string expected)
                   (Option.value_map got ~default:"(not evaluable)"
                      ~f:Z.to_string))
                (Option.value_map got ~default:false ~f:(Z.equal expected))))

let () =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  (* --- the model-based-instantiation model --- *)
  (match solve ctx mbqi_query with
  | None -> check "the validation query is satisfiable" false
  | Some model ->
      check "0: the model interprets an auxiliary function (else vacuous)"
        (has_function_interp model);
      (* every region k!18 distinguishes, its boundaries, and far outside *)
      properties_1_2 ctx model ~label:""
        ~indices:[ -100; 0; 1234; 1235; 1236; 1237; 1238; 7718; 7719; 10000 ]);
  (* --- an [as-array] whose function applies another auxiliary function --- *)
  (match solve ctx as_array_query with
  | None -> check "the as-array query is satisfiable" false
  | Some model ->
      check "4: x0 is an as-array of a function applying another (else vacuous)"
        (match
           List.find (Z3.Model.get_const_decls model) ~f:(fun d ->
               String.equal "x0" (Z3.Symbol.to_string (Z3.FuncDecl.get_name d)))
         with
        | None -> false
        | Some d -> (
            match Z3.Model.get_const_interp model d with
            | Some e when Z3.Z3Array.is_as_array e -> (
                match
                  Z3.FuncDecl.get_parameters (Z3.Expr.get_func_decl e)
                  |> List.hd_exn |> Z3.FuncDecl.Parameter.get_func_decl
                  |> Z3.Model.get_func_interp model
                with
                | Some fi ->
                    Z3Smt.Z3interface.applies_interpreted_function model
                      (Z3.Model.FuncInterp.get_else fi)
                | None -> false)
            | _ -> false));
      (* every region k!12 distinguishes, its boundaries, and far outside *)
      properties_1_2 ctx model ~label:"as-array: "
        ~indices:[ -100; -1; 0; 1; 2; 1237; 1238; 1239; 7718; 7719; 10000 ]);
  (* --- a model with no auxiliary function --- *)
  (match solve ctx plain_query with
  | None -> check "the plain query is satisfiable" false
  | Some model ->
      check "3: the plain model interprets no function"
        (not (has_function_interp model));
      let values = decoded ctx model in
      check "3: every constant of the plain model is decoded"
        (List.length values = List.length (Z3.Model.get_const_decls model));
      List.iter (Z3.Model.get_const_decls model) ~f:(fun decl ->
          let name = Z3.Symbol.to_string (Z3.FuncDecl.get_name decl) in
          match Z3.Model.get_const_interp model decl with
          | None -> check (sprintf "3: %s has an interpretation" name) false
          | Some e -> (
              let plain =
                Z3Smt.Z3interface.term_of ctx [] [] Set.Poly.empty
                @@ Z3Smt.Z3interface.expand_as_array ctx model e
              in
              match List.Assoc.find values name ~equal:String.equal with
              | None -> check (sprintf "3: %s is decoded" name) false
              | Some t ->
                  check
                    (sprintf "3: %s decodes as %s, plainly %s" name
                       (Term.str_of t) (Term.str_of plain))
                    Stdlib.(t = plain))));
  printf "model aux function: %d ok, %d violations\n" !ok !violations;
  if !violations > 0 then exit 1
