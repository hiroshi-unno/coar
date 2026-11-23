(* Does solving an affine equation for a variable return a root?

   [AffineTerm.extract_term (x, s) simp t] is used to turn a qualifier
   [t = 0] that mentions an unknown's result [x] into a candidate result term:
   the term [r] it returns must make [t[x := r]] zero for every value of the
   other variables.  [AffineTerm.extract_terms_from_formula] does the same
   from an equation [t1 = t2], after normalising it.

   The default reading of [x]'s coefficient takes it to be 1 whatever it is,
   so for a coefficient of -1 it returns the negation of the root and for one
   of magnitude 2 or more (where no integer term is a root in general) it
   returns a term that is not a root.  [~exact_coeff:true] reads the
   coefficient exactly.

   This draws random linear equations [c_x x + c_y y + c_z z + c_0 = 0] with
   coefficients in -3..3, the monomials spread over both sides of the
   equation in random shapes ([k * v], [v * k], [-v], [v]), over the integers
   and over the reals, and checks, for both entry points:
   - soundness: every returned term, substituted for [x], makes the two sides
     evaluate equal at 30 random points of [y] and [z];
   - completeness of the exact reading on the direct entry point: a root is
     returned whenever [c_x] is 1 or -1 (integers) or nonzero (reals).

   For integer cases it also draws an atom [e rem k = 0], [e div k >= 0] or
   [e div k <= 0] over the same affine [e], a constant [k] and a random
   rounding mode, and checks that every returned term satisfies it.

   Usage: affine_extract.exe [exact|legacy] [cases]
   [exact] (the default) checks the exact reading and must report no
   violation; [legacy] checks the default reading and is expected to fail,
   with violations exactly at [c_x] = -1 or |c_x| >= 2 -- it shows the check
   can see the defect.  Exit status 0 when no violation is found.
   Expected output with [exact]: "... 0 unsound, 0 incomplete". *)
open Core
open Ast
open Ast.LogicOld

let exact =
  match Sys.get_argv () with [| _ |] -> true | a -> String.(a.(1) <> "legacy")

let cases =
  match Sys.get_argv () with [| _; _; n |] -> Int.of_string n | _ -> 2000

let () = Random.init 20261102
let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let z = Ident.Tvar "z"
let simplify_term t = Normalizer.normalize_term (Evaluator.simplify_term t)

type sort_ops = {
  sort : Sort.t;
  lit : int -> Term.t;
  add : Term.t -> Term.t -> Term.t;
  sub : Term.t -> Term.t -> Term.t;
  mul : Term.t -> Term.t -> Term.t;
  neg : Term.t -> Term.t;
  name : string;
}

let int_ops =
  {
    sort = T_int.SInt;
    lit = (fun n -> T_int.mk_int (Z.of_int n));
    add = T_int.mk_add ?info:None;
    sub = T_int.mk_sub ?info:None;
    mul = T_int.mk_mul ?info:None;
    neg = T_int.mk_neg ?info:None;
    name = "int";
  }

let real_ops =
  {
    sort = T_real.SReal;
    lit = (fun n -> T_real.mk_real (Q.of_int n));
    add = T_real.mk_radd ?info:None;
    sub = T_real.mk_rsub ?info:None;
    mul = T_real.mk_rmul ?info:None;
    neg = T_real.mk_rneg ?info:None;
    name = "real";
  }

(* a monomial [k * v] in a random shape; [k <> 0] *)
let monomial ops k v =
  let tv = Term.mk_var v ops.sort in
  match k with
  | 1 -> tv
  | -1 when Random.bool () -> ops.neg tv
  | _ ->
      if Random.bool () then ops.mul (ops.lit k) tv else ops.mul tv (ops.lit k)

(* [lhs], [rhs] with [lhs - rhs] = [cx x + cy y + cz z + c0] *)
let equation ops cx cy cz c0 =
  let parts =
    List.filter_map
      [ (cx, Some x); (cy, Some y); (cz, Some z); (c0, None) ]
      ~f:(fun (k, v) -> if k = 0 then None else Some (k, v))
  in
  let lhs, rhs = List.partition_tf parts ~f:(fun _ -> Random.bool ()) in
  let side negate parts =
    let terms =
      List.map parts ~f:(fun (k, v) ->
          let k = if negate then -k else k in
          match v with None -> ops.lit k | Some v -> monomial ops k v)
    in
    match terms with
    | [] -> ops.lit 0
    | t :: ts -> List.fold ts ~init:t ~f:ops.add
  in
  (side false lhs, side true rhs)

let value_equal v1 v2 =
  match (v1, v2) with
  | Value.Int a, Value.Int b -> Z.equal a b
  | Value.Real a, Value.Real b -> Q.equal a b
  | _ -> false

(* does [r] make [lhs = rhs] hold at 30 random points? *)
let is_root ops lhs rhs r =
  List.for_all (List.init 30 ~f:Fn.id) ~f:(fun _ ->
      let pt =
        Map.Poly.of_alist_exn
          [
            (x, r);
            (y, ops.lit (Random.int_incl (-20) 20));
            (z, ops.lit (Random.int_incl (-20) 20));
          ]
      in
      let ground t =
        Term.subst
          (Map.Poly.of_alist_exn
             [ (y, Map.Poly.find_exn pt y); (z, Map.Poly.find_exn pt z) ])
        @@ Term.subst (Map.Poly.singleton x r) t
      in
      try
        value_equal
          (Evaluator.eval_term (ground lhs))
          (Evaluator.eval_term (ground rhs))
      with exn_ when not (Common.Timer.is_async exn_) -> false)

let unsound = Hashtbl.create (module String)
let incomplete = ref 0
let returned = ref 0

let bump key =
  Hashtbl.update unsound key ~f:(function None -> 1 | Some n -> n + 1)

let coeff_class cx =
  if cx = 1 then "c=1"
  else if cx = -1 then "c=-1"
  else if cx = 0 then "c=0"
  else "|c|>=2"

let report_case ~entry ops cx lhs rhs r =
  bump (sprintf "%s %s %s" entry ops.name (coeff_class cx));
  if Hashtbl.length unsound <= 8 then
    printf "  unsound (%s, %s): %s = %s  gives x := %s\n" entry ops.name
      (Term.str_of lhs) (Term.str_of rhs) (Term.str_of r)

let () =
  for _ = 1 to cases do
    let ops = if Random.int 4 = 0 then real_ops else int_ops in
    let r () = Random.int_incl (-3) 3 in
    let cx = r () and cy = r () and cz = r () and c0 = r () in
    let cx = if cx = 0 then 1 + Random.int 3 else cx in
    let lhs, rhs = equation ops cx cy cz c0 in
    (* the direct entry point, on [lhs - rhs] *)
    let direct =
      AffineTerm.extract_term ~exact_coeff:exact (x, ops.sort) simplify_term
        (ops.sub lhs rhs)
    in
    Set.iter direct ~f:(fun r ->
        incr returned;
        if not (is_root ops lhs rhs r) then
          report_case ~entry:"term" ops cx lhs rhs r);
    let wants_root = Stdlib.(ops.sort = T_real.SReal) || cx = 1 || cx = -1 in
    if exact && wants_root && Set.is_empty direct then (
      incr incomplete;
      if !incomplete <= 4 then
        printf "  incomplete: %s = %s  gives nothing\n" (Term.str_of lhs)
          (Term.str_of rhs));
    (* the formula entry point, as qualifiers use it *)
    let from_formula =
      AffineTerm.extract_terms_from_formula ~exact_coeff:exact (x, ops.sort)
        simplify_term Normalizer.normalize (Formula.eq lhs rhs)
    in
    Set.iter from_formula ~f:(fun r ->
        incr returned;
        if not (is_root ops lhs rhs r) then
          report_case ~entry:"formula" ops cx lhs rhs r);
    (* a divisibility or quotient atom over the same affine argument, as
       the modulus qualifiers produce them: every returned term must satisfy
       it (only the exact reading solves through [rem]/[div]) *)
    if Stdlib.(ops.sort = T_int.SInt) then
      let e = simplify_term (ops.sub lhs rhs) in
      let k =
        T_int.mk_int (Z.of_int (List.random_element_exn [ 2; 3; 5; -3; 10 ]))
      in
      let m =
        List.random_element_exn
          Value.[ Euclidean; Truncated; Flooring; Ceiling ]
      in
      let atom =
        match Random.int 3 with
        | 0 -> Formula.eq (T_int.mk_rem m e k) (T_int.zero ())
        | 1 -> Formula.geq (T_int.mk_div m e k) (T_int.zero ())
        | _ -> Formula.leq (T_int.mk_div m e k) (T_int.zero ())
      in
      let terms =
        AffineTerm.extract_terms_from_formula ~exact_coeff:exact (x, ops.sort)
          simplify_term Normalizer.normalize atom
      in
      Set.iter terms ~f:(fun r ->
          incr returned;
          let holds =
            List.for_all (List.init 30 ~f:Fn.id) ~f:(fun _ ->
                let sub =
                  Map.Poly.of_alist_exn
                    [
                      (y, ops.lit (Random.int_incl (-20) 20));
                      (z, ops.lit (Random.int_incl (-20) 20));
                    ]
                in
                try
                  Evaluator.eval
                    (Formula.subst sub
                    @@ Formula.subst (Map.Poly.singleton x r) atom)
                with exn_ when not (Common.Timer.is_async exn_) -> false)
          in
          if not holds then (
            bump (sprintf "divisibility %s" (coeff_class cx));
            if Hashtbl.length unsound <= 8 then
              printf "  unsound (divisibility): %s  gives x := %s\n"
                (Formula.str_of atom) (Term.str_of r)))
  done;
  let n_unsound =
    Hashtbl.fold unsound ~init:0 ~f:(fun ~key:_ ~data acc -> acc + data)
  in
  List.iter
    (List.sort ~compare:String.compare (Hashtbl.keys unsound))
    ~f:(fun k ->
      printf "  unsound by entry/sort/coefficient: %s: %d\n" k
        (Hashtbl.find_exn unsound k));
  printf
    "%s reading: %d equations, %d terms returned, %d unsound, %d incomplete\n"
    (if exact then "exact" else "legacy")
    cases !returned n_unsound !incomplete;
  if n_unsound > 0 || !incomplete > 0 then exit 1
