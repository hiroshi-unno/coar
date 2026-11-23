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

Copy 2's angelic choice in the loop (one more iteration or exit) is made by the
functional predicate FN_R_sel(pr, x2, low2, c): c = 0 is one more iteration,
any other c is the exit.  The same choice is read by the step clauses of Inv
and by the well-foundedness clause WF_R2, which ranks copy 2's iterations once
copy 1 has returned with its prophecy correct: TS-GNI requires copy 2 to
terminate with a matching result, and copy 2 can diverge.  WF_R2 also reads
the prophecy, which does not change along a run, because copy 2 terminates by
counting up to copy 1's predicted result.
(Changed 2026-11-15.  The earlier version wrote the choice as a head
disjunction of two Inv atoms and had no well-foundedness clause, so copy 2
was never required to terminate; adding a well-foundedness clause with a head
disjunction of its own would let it choose independently of Inv's choice.)
*)

Inv(pr (* prophecy variable for the return value of Copy 1 *),
    0, b, b1 : bool, x1, low1, b2 : bool, x2, low2) :-
  FN_DB(x1, low1, x2, low2, b),
  b1, b2, low1 = low2,
  x1 = nd1,
  x2 = low2.
Inv(pr, d', b, b1' : bool, x1', low1, b2 : bool, x2, low2) :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  SchTF(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  b1 and (x1 >= low1 and !b1' and x1' = x1 or
          x1 < low1 and b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  (!b1 and pr = x1 or !b2 or d' = d + 1).
Inv(pr, d', b, b1 : bool, x1, low1, b2' : bool, x2', low2) :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  SchFT(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  FN_R_sel(pr, x2, low2, c),
  b2 and (c = 0 and b2' and x2' = x2 + 1 or
          c <> 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2,
  (!b1 and pr = x1 or !b2 or d' = d - 1).
Inv(pr, d, b, b1' : bool, x1', low1, b2' : bool, x2', low2) :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  SchTT(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  b1 and (x1 >= low1 and !b1' and x1' = x1 or
          x1 < low1 and b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  FN_R_sel(pr, x2, low2, c),
  b2 and (c = 0 and b2' and x2' = x2 + 1 or
          c <> 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2.

b1 or pr <> x1 :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  SchTF(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  b2.
b2 :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  SchFT(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  b1 or pr <> x1.
SchTF(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
SchFT(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
SchTT(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2) :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2), b1 or pr <> x1 or b2.
-b <= d and d <= b and b >= 0 :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2), b1 or pr <> x1, b2.

x1 = x2 :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  !b1 and pr = x1 (* if the prophecy is correct *), !b2.

WF_R2(pr, x2, low2, pr, x2', low2) :-
  Inv(pr, d, b, b1 : bool, x1, low1, b2 : bool, x2, low2),
  !b1 and pr = x1 (* if the prophecy is correct *),
  b2, FN_R_sel(pr, x2, low2, c), c = 0 and x2' = x2 + 1.
