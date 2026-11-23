(* Does the native PQE encoder's count-only classifier [cav22_shape] put each
   case where it belongs?  The shape counted is the consecution condition of
   Ji, Fu, Fang and Chen, "Affine Loop Invariant Generation via Matrix
   Algebra", CAV 2022: an affine template [f(c, x)] in the premise and the
   same template after a deterministic affine update, [f(c, T x + b)], in the
   conclusion.  Each row below is a premise atom [f], a conclusion [g] and
   the class expected; the classifier reads only the two polynomials, so no
   solver runs.  Prints one line per row and a tally [ok=N bad=K]; exits 1
   when a row disagrees. *)
open Core
module N = PolyQEnt.Native
module P = N.P

let v = P.var
let q n = P.const (Q.of_int n)
let ( + ) = P.add
let ( - ) = P.sub
let ( * ) = P.mul
let unknowns = String.Set.of_list [ "c0"; "c1"; "c2"; "d0"; "d1" ]
let in_x x = String.is_prefix x ~prefix:"x" || String.is_prefix x ~prefix:"y"
let is_unknown x = Set.mem unknowns x

(* the template c1 x1 + c2 x2 + c0, with [s1], [s2] put for x1, x2 *)
let templ s1 s2 = (v "c1" * s1) + (v "c2" * s2) + v "c0"
let f = templ (v "x1") (v "x2")

let str = function
  | `Other_unknowns -> "other_unknowns"
  | `Not_template -> "not_template"
  | `Not_composition -> "not_composition"
  | `Composition (true, _) -> "identity"
  | `Composition (false, true) -> "composition_renamed"
  | `Composition (false, false) -> "composition"

let rows =
  [
    (* x1 := x1 + x2, x2 := 2 x2 + 1 *)
    ("affine update", f, templ (v "x1" + v "x2") ((q 2 * v "x2") + q 1), "composition");
    ("identity", f, f, "identity");
    ("swap", f, templ (v "x2") (v "x1"), "composition");
    (* the update stated by premise equations over y1, y2 *)
    ("renamed", f, templ (v "y1") (v "y2"), "composition_renamed");
    ("other unknowns", f, (v "d1" * v "x1") + v "d0", "other_unknowns");
    ("one unknown more", f, templ (v "x1") (v "x2") + (v "d0" * v "x1"), "other_unknowns");
    (* an expectation over two branches is not one composition *)
    ( "expectation",
      f,
      P.scale (Q.of_ints 1 2) (templ (v "x1" + q 1) (v "x2"))
      + P.scale (Q.of_ints 1 2) (templ (v "x1" - q 1) (v "x2")),
      "identity" );
    ( "expectation, drift",
      f,
      P.scale (Q.of_ints 1 3) (templ (v "x1" + q 1) (v "x2"))
      + P.scale (Q.of_ints 2 3) (templ (v "x1" - q 1) (v "x2")),
      "composition" );
    ("scaled conclusion", f, P.scale (Q.of_int 2) f, "not_composition");
    ("quadratic update", f, templ (v "x1" * v "x1") (v "x2"), "not_template");
    ("bilinear unknowns", f, (v "c1" * v "c2" * v "x1") + v "c0" + (v "c2" * v "x2"), "not_template");
    ("constant shifted", f, templ (v "x1") (v "x2") + q 1, "not_composition");
  ]

let () =
  let ok = ref 0 and bad = ref 0 in
  List.iter rows ~f:(fun (name, f, g, want) ->
      let got = str (N.cav22_shape ~in_x ~is_unknown f g) in
      let good = String.equal got want in
      if good then incr ok else incr bad;
      printf "%s %s: got %s, want %s\n" (if good then "ok " else "BAD") name got want);
  printf "ok=%d bad=%d\n" !ok !bad;
  if !bad > 0 then exit 1
