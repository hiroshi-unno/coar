(* Does the relativisation of admissible and integrable answer positions
   ([PCSP.Problem.relativise_prop_positions]) add exactly one premise per real
   component of each such application's last argument, and nothing else?

   The answer position of these two kinds ranges over the non-negative reals in
   the source semantics, while the solver gives it the sort [Real].  The
   relativisation conjoins [0 <= t] to the premise of a clause (written here as
   the disjunct [t < 0] of its pure part) for every real component [t] of the
   last argument of every application of such an unknown, body or head.  This
   checks, on hand-built clauses:
   - a head application gets its premise (the case that removes a negative
     demand), and so does a body one;
   - an integrable unknown's sample position is not guarded, only its answer;
   - a conditioned admissible unknown's pair gets one premise per component;
   - the same answer term in two applications gets one premise;
   - a clause with only ordinary unknowns, and a problem with no kinded
     unknown, are left exactly as they were;
   - the formula form gets the same premises as the clause form;
   - the sort-separation check reports a variable used both as an answer value
     and as a sample, and nothing on a separated clause.

   Build and run with
     dune build test/prop_relativise.exe && ./_build/default/test/prop_relativise.exe *)

open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let rec count_rlt = function
  | Con (ExtTerm.RLt, _) -> 1
  | App (t1, t2, _) -> count_rlt t1 + count_rlt t2
  | TyApp (t, _, _) -> count_rlt t
  | Bin (_, _, _, t, _) -> count_rlt t
  | Let (_, _, t1, t2, _) -> count_rlt t1 + count_rlt t2
  | TyLam (_, t, _) -> count_rlt t
  | Var _ | Con _ -> 0

let tv s = Ident.Tvar s

let v = tv "v"
and w = tv "w"
and y = tv "y"
and x = tv "x"
and t = tv "t"

let a = tv "A"
and i = tv "I"
and c = tv "C"
and r = tv "R"

let pair = [ ExtTerm.SReal; ExtTerm.SReal ]
let rv z = ExtTerm.mk_var z

let senv =
  Map.Poly.of_alist_exn
    [
      (a, Sort.mk_fun [ ExtTerm.SReal; ExtTerm.SBool ]);
      (i, Sort.mk_fun [ ExtTerm.SReal; ExtTerm.SReal; ExtTerm.SBool ]);
      (c, Sort.mk_fun [ ExtTerm.STuple pair; ExtTerm.SBool ]);
      (r, Sort.mk_fun [ ExtTerm.SInt; ExtTerm.SBool ]);
    ]

let kind_map =
  Map.Poly.of_alist_exn
    [ (a, Kind.Adm Kind.Adm_expectation); (i, Kind.Integ); (c, Kind.Adm Kind.Adm_conditional); (r, Kind.Ord) ]

let app p args = ExtTerm.mk_var_app p args

let reals zs =
  Map.Poly.of_alist_exn (List.map zs ~f:(fun z -> (z, ExtTerm.SReal)))

let minus_one = ExtTerm.mk_real (Q.of_int (-1))
let neq s t1 t2 = ExtTerm.mk_apps (ExtTerm.mk_neq s) [ t1; t2 ]

let clauses =
  [
    (* fact: A(v) <= v = -1 *)
    ( "head",
      ( reals [ v ],
        Set.Poly.singleton (app a [ rv v ]),
        Set.Poly.empty,
        neq ExtTerm.SReal (rv v) minus_one ),
      1 );
    (* goal: false <= A(v) /\ I(y, w) /\ v <> w *)
    ( "body, sample unguarded",
      ( reals [ v; w; y ],
        Set.Poly.empty,
        Set.Poly.of_list [ app a [ rv v ]; app i [ rv y; rv w ] ],
        ExtTerm.mk_apps (ExtTerm.mk_eq ExtTerm.SReal) [ rv v; rv w ] ),
      2 );
    (* C(t) <= t <> t, the pair's two components *)
    ( "conditioned pair",
      ( Map.Poly.singleton t (ExtTerm.STuple pair),
        Set.Poly.singleton (app c [ rv t ]),
        Set.Poly.empty,
        ExtTerm.mk_bool false ),
      2 );
    (* A(v) <= A(v): one term, two applications *)
    ( "shared answer term",
      ( reals [ v ],
        Set.Poly.singleton (app a [ rv v ]),
        Set.Poly.singleton (app a [ rv v ]),
        ExtTerm.mk_bool false ),
      1 );
    (* R(x) <= x <> 0: nothing kinded *)
    ( "ordinary clause",
      ( Map.Poly.singleton x ExtTerm.SInt,
        Set.Poly.singleton (app r [ rv x ]),
        Set.Poly.empty,
        neq ExtTerm.SInt (rv x) (ExtTerm.zero ()) ),
      0 );
  ]

let () =
  List.iter clauses ~f:(fun (name, cl, expected) ->
      let pcsp =
        PCSP.Problem.of_clauses
          (Set.Poly.singleton (Clause.canon cl))
          ~params:(PCSP.Params.make ~kind_map senv)
      in
      let rel = PCSP.Problem.relativise_prop_positions pcsp in
      let before = PCSP.Problem.clauses_of pcsp
      and after = PCSP.Problem.clauses_of rel in
      let _, ps, ns, phi = Set.choose_exn before
      and _, ps', ns', phi' = Set.choose_exn after in
      check
        (sprintf "clause form, %s: %d premise(s) added, atoms kept" name
           expected)
        (count_rlt phi' - count_rlt phi = expected
        && Set.equal ps ps' && Set.equal ns ns'
        && (expected > 0 || Stdlib.(phi = phi')));
      (* the formula form of the same clause *)
      let raw =
        PCSP.Problem.of_formulas
          (Set.Poly.singleton (Clause.to_senv_formula (Clause.canon cl)))
          ~params:(PCSP.Params.make ~kind_map senv)
      in
      let rel_raw = PCSP.Problem.relativise_prop_positions raw in
      let f = snd (Set.choose_exn (PCSP.Problem.formulas_of raw))
      and f' = snd (Set.choose_exn (PCSP.Problem.formulas_of rel_raw)) in
      check
        (sprintf "formula form, %s: %d premise(s) added" name expected)
        (count_rlt f' - count_rlt f = expected));
  (* no kinded unknown at all: the problem itself is returned *)
  let plain =
    PCSP.Problem.of_clauses
      (Set.Poly.singleton
         (Clause.canon
            ( Map.Poly.singleton x ExtTerm.SInt,
              Set.Poly.singleton (app r [ rv x ]),
              Set.Poly.empty,
              ExtTerm.mk_bool false )))
      ~params:
        (PCSP.Params.make
           (Map.Poly.singleton r (Sort.mk_fun [ ExtTerm.SInt; ExtTerm.SBool ])))
  in
  check "no kinded unknown: the same problem"
    (phys_equal plain (PCSP.Problem.relativise_prop_positions plain));
  (* sort separation *)
  let viol cl =
    PCSP.Problem.prop_position_violations
      (PCSP.Problem.of_clauses
         (Set.Poly.singleton (Clause.canon cl))
         ~params:(PCSP.Params.make ~kind_map senv))
  in
  check "sort separation: an answer value used as a sample is reported"
    (Set.equal
       (viol
          ( reals [ v; w ],
            Set.Poly.singleton (app i [ rv v; rv w ]),
            Set.Poly.singleton (app a [ rv v ]),
            ExtTerm.mk_bool false ))
       (Set.Poly.singleton v));
  check "sort separation: a separated clause reports nothing"
    (Set.is_empty
       (viol
          ( reals [ v; w; y ],
            Set.Poly.singleton (app i [ rv y; rv w ]),
            Set.Poly.singleton (app a [ rv v ]),
            ExtTerm.mk_bool false )));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
