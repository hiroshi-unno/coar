(* The certificate record of the exponential-template stage ([QflExpTempl]):
   everything a separate checker needs to re-derive and decide the
   obligations of an answer from the input system alone, written as one JSON
   line on stderr, prefixed by [[exp-certificate] ].  Every number is an
   exact rational written as ["p"] or ["p/q"].

   What the record states (the checker trusts none of it beyond its meaning;
   each claim is re-checked there):
   - [mode]: ["upper"] (a pre-fixpoint [theta]), ["upper_compl"] (a
     pre-fixpoint [1 - theta] with [theta <= 1]), ["lower_compl"] and
     ["lower_direct"] (a post-fixpoint [1 - theta] or [theta] under the
     lower-bound rule with [u = 1] on template pieces, exact constants
     elsewhere, and an affine ranking supermartingale; or, with [expu], an
     exponential [u]), ["upper_polyexp"] (a pre-fixpoint
     [(c / t^s0) * t^v * h((v - s0) / sc)] with a polynomial [h]);
   - [system]: the system the stage read, as CoAR prints it;
   - [query]: the query, its [kind] ["ub"] ([X s0 <= c]) or ["lb"] ([X s0
     >= c], answered with the verdicts swapped);
   - [boxes]: [null], or the interval closed set the pieces were restricted
     to: per cut equation a box (per coordinate [[lo, hi]], [null] for no
     bound) or [null] for an equation no reached state is in;
   - [lattice]: for each equation reachable from the query, per coordinate,
     the denominator [d] of the lattice [(1/d)Z] it takes values in, or
     [null] for the reals (a claimed closed set);
   - [cut]: the equations given a template (the others are inlined);
   - [levels]: [null], or per cut equation [null] or [[i, b, d, kk]]: its
     pieces with applications cut along coordinate [i], which lies on the
     lattice [(1/d)Z], into the levels [v_i = b + j/d] ([j < kk]) and the
     rest [v_i >= b + kk/d] (a partition of the lattice states, so the
     system is unchanged), each level a class of its own;
   - [classes]: per cut equation, its classes, each a polyhedron [hull]
     (rows [co_1 .. co_n k] meaning [co . v + k <= 0]) and either a template
     id or the constant [value];
   - [params]: rationals [r_1 .. r_m]; [templates]: per template id, the
     prefactor [u] and the exponent matrix [exps] ([n] rows of [m]
     rationals), the template being [u * prod_l r_l^(sum_i exps_il v_i)];
     or, for ["upper_polyexp"], [poly]: the bases [t], the centre [s0], the
     scales [sc], [c], and [h] as monomials (exponent vectors) with
     coefficients;
   - [expu]: [null], or [lambda] and [psi_offset]: template [t + psi_offset]
     is [u]'s template [psi] on the class of template [t];
   - [ranking] (lower modes with [u = 1]): per template id, the affine
     ranking function as [a_1 .. a_n b] ([a . v + b]). *)

open Core

type json =
  | S of string
  | B of bool
  | Null
  | L of json list
  | O of (string * json) list

let rec to_buffer buf = function
  | S s ->
      Buffer.add_char buf '"';
      String.iter s ~f:(fun c ->
          match c with
          | '"' -> Buffer.add_string buf "\\\""
          | '\\' -> Buffer.add_string buf "\\\\"
          | c when Char.to_int c < 0x20 -> Buffer.add_string buf (sprintf "\\u%04x" (Char.to_int c))
          | c -> Buffer.add_char buf c);
      Buffer.add_char buf '"'
  | B b -> Buffer.add_string buf (if b then "true" else "false")
  | Null -> Buffer.add_string buf "null"
  | L l ->
      Buffer.add_char buf '[';
      List.iteri l ~f:(fun i x ->
          if i > 0 then Buffer.add_char buf ',';
          to_buffer buf x);
      Buffer.add_char buf ']'
  | O kvs ->
      Buffer.add_char buf '{';
      List.iteri kvs ~f:(fun i (k, v) ->
          if i > 0 then Buffer.add_char buf ',';
          to_buffer buf (S k);
          Buffer.add_char buf ':';
          to_buffer buf v);
      Buffer.add_char buf '}'

let to_string j =
  let buf = Buffer.create 4096 in
  to_buffer buf j;
  Buffer.contents buf

let q (x : Q.t) = S (Q.to_string x)
let qs (xs : Q.t array) = L (List.map (Array.to_list xs) ~f:q)

(* Print the record; off the answer path (stderr only). *)
let emit (j : json) = Out_channel.eprintf "[exp-certificate] %s\n%!" (to_string j)
