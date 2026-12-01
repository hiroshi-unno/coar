(*
if (high) {
  x = *; // needs to depend on the return value of the other copy
  if (x >= low) { return x; } else { while (1) { } }
} else {
  x = low;
  while ( * ) { x++; }
  return x;
}

Copy 1 is scheduled demonically
Copy 2 is scheduled angelically

specialized with high1 and !high2

TS_GNI_hTF_sat.clp with two of its unknowns given by hand, both from the
known solution (witness/TS_GNI_hTF_sat.sol and its soundness argument):
- the choice function FN_R_sel(pr, x2, low2, c) is c = ite(x2 < pr, 0, 1):
  copy 2 iterates while it is below copy 1's predicted result;
- the scheduler runs both copies together: SchTT is true, SchTF and SchFT
  are false, so the clauses with SchTF or SchFT in the body hold trivially
  and are left out, and so is the clause whose head is the disjunction of the
  three (SchTT holds); the lag d then stays 0.
Left to the solver: Inv, WF_R2 and FN_DB.  After preprocessing the remaining
invariant's smallest disjunctive normal form has six disjuncts:
b >= 0 /\ x2 >= low /\ (pr < low \/ x2 <= pr) /\ (b2 \/ x2 >= pr)
/\ (b1 \/ x1 >= low).  It is the smallest known input whose answer needs an
epoch started at a six-disjunct invariant template, so it is the input for a
change to how far the template restart's disjunct schedule climbs.
*)

Inv(pr (* prophecy variable for the return value of Copy 1 *),
    0, b, b1 : bool, x1, low1, b2 : bool, x2, low2) :-
  FN_DB(x1, low1, x2, low2, b),
  b1, b2, low1 = low2,
  x1 = nd1,
  x2 = low2.
Inv(pr, d, b, b1' : bool, x1', low1, b2' : bool, x2', low2) :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  b1 and (x1 >= low1 and !b1' and x1' = x1 or
          x1 < low1 and b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  (x2 < pr and c = 0 or x2 >= pr and c = 1),
  b2 and (c = 0 and b2' and x2' = x2 + 1 or
          c <> 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2.

-b <= d and d <= b and b >= 0 :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2), b1 or pr <> x1, b2.

x1 = x2 :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  !b1 and pr = x1 (* if the prophecy is correct *), !b2.

WF_R2(pr, x2, low2, pr, x2', low2) :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  !b1 and pr = x1 (* if the prophecy is correct *),
  b2, (x2 < pr and c = 0 or x2 >= pr and c = 1), c = 0 and x2' = x2 + 1.
