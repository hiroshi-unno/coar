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

The encoding has no prophecy variable for copy 1's result, so copy 2 must choose its value
before copy 1 returns.  With !high1 and high2, copy 1 can return any value at least low,
and no single choice of copy 2 matches all of them, so the constraints are unsatisfiable
although the property holds: this is why the prophecy variable was introduced.

Copy 2's angelic choice in the !high loop (one more iteration or exit) is made by the
functional predicate FN_R_sel(x2, high2, low2, c): c = 0 is one more iteration, any other
c is the exit; every c leads to a successor.  The same choice is read by the step clauses
of Inv and by the well-foundedness clause WF_R2, which ranks copy 2's moves once copy 1 has
returned.
(Changed 2026-11-19.  The earlier version wrote the !high loop's choice as a head
disjunction of two Inv atoms and ranked only the high branch's while (1), so copy 2 was
never required to leave the !high loop, which is unsound for TS-GNI.  Every solution of
the new clauses is one of the old, so the verdict is unchanged.)
*)

Inv(0, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2) :-
  FN_DB(x1, high1 : bool, low1, x2, high2 : bool, low2, b),
  b1, b2, low1 = low2,
  high1 and x1 = nd1 or
  !high1 and x1 = low1,
  high2 and FN_R(high2 : bool, low2, x2) or
  !high2 and x2 = low2.
Inv(d', b, b1' : bool, x1', high1 : bool, low1, b2 : bool, x2, high2 : bool, low2) :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchTF(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  high1 and b1 and (x1 >= low1 and !b1' and x1' = x1 or
                    x1 < low1 and b1' and x1' = x1) or
  !high1 and b1 and (b1' and x1' = x1 + 1 or !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  (!b1 or !b2 or d' = d + 1).
Inv(d', b, b1 : bool, x1, high1 : bool, low1, b2' : bool, x2', high2 : bool, low2) :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchFT(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  FN_R_sel(x2, high2 : bool, low2, c),
  high2 and b2 and (x2 >= low2 and !b2' and x2' = x2 or
                    x2 < low2 and b2' and x2' = x2) or
  !high2 and b2 and (c = 0 and b2' and x2' = x2 + 1 or
                     c <> 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2,
  (!b1 or !b2 or d' = d - 1).
Inv(d, b, b1' : bool, x1', high1 : bool, low1, b2' : bool, x2', high2 : bool, low2) :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchTT(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  high1 and b1 and (x1 >= low1 and !b1' and x1' = x1 or
                    x1 < low1 and b1' and x1' = x1) or
  !high1 and b1 and (b1' and x1' = x1 + 1 or !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  FN_R_sel(x2, high2 : bool, low2, c),
  high2 and b2 and (x2 >= low2 and !b2' and x2' = x2 or
                    x2 < low2 and b2' and x2' = x2) or
  !high2 and b2 and (c = 0 and b2' and x2' = x2 + 1 or
                     c <> 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2.

b1 :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchTF(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  b2.
b2 :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchFT(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  b1.
SchTF(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
SchFT(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
SchTT(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2) :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2), b1 or b2.
-b <= d and d <= b and b >= 0 :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2), b1, b2.

x1 = x2 :- Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2), !b1, !b2.

WF_R2(x2, high2 : bool, low2, x2', high2 : bool, low2) :-
  Inv(d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  !b1,
  b2, FN_R_sel(x2, high2 : bool, low2, c),
  high2 and x2 < low2 and x2' = x2 or
  !high2 and c = 0 and x2' = x2 + 1.
