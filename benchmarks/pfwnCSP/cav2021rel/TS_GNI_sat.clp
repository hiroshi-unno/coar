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

Copy 2's angelic choice in the !high loop (one more iteration or exit) is made by the
functional predicate FN_R_sel(pr, x2, high2, low2, c): c = 0 is one more iteration,
any other c is the exit; every c leads to a successor.  The same choice is read by the
step clauses of Inv and by the well-foundedness clause WF_R2, which ranks copy 2's
moves once copy 1 has returned with its prophecy correct: TS-GNI requires copy 2 to
terminate with a matching result, and copy 2 can diverge in either branch.  WF_R2
reads the prophecy, which does not change along a run, because copy 2 terminates by
counting up to copy 1's predicted result.
(Changed 2026-11-19.  The earlier version wrote the !high loop's choice as a head
disjunction of two Inv atoms and its well-foundedness clause ranked only the high
branch's while (1), so copy 2 was never required to leave the !high loop: a solution
could keep it looping and never reach the check of the results, which is unsound for
TS-GNI.  A well-foundedness clause with a head disjunction of its own would choose
independently of Inv's choice and be unsound too.)
*)

Inv(pr (* prophecy variable for the return value of Copy 1 *),
    0, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2) :-
  FN_DB(x1, high1 : bool, low1, x2, high2 : bool, low2, b),
  b1, b2, low1 = low2,
  high1 and x1 = nd1 or
  !high1 and x1 = low1,
  high2 and FN_R(pr, high2 : bool, low2, x2) or
  !high2 and x2 = low2.
Inv(pr, d', b, b1' : bool, x1', high1 : bool, low1, b2 : bool, x2, high2 : bool, low2) :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchTF(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  high1 and b1 and (x1 >= low1 and !b1' and x1' = x1 or
                    x1 < low1 and b1' and x1' = x1) or
  !high1 and b1 and (b1' and x1' = x1 + 1 or !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  (!b1 or !b2 or d' = d + 1).
Inv(pr, d', b, b1 : bool, x1, high1 : bool, low1, b2' : bool, x2', high2 : bool, low2) :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchFT(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  FN_R_sel(pr, x2, high2 : bool, low2, c),
  high2 and b2 and (x2 >= low2 and !b2' and x2' = x2 or
                    x2 < low2 and b2' and x2' = x2) or
  !high2 and b2 and (c = 0 and b2' and x2' = x2 + 1 or
                     c <> 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2,
  (!b1 or !b2 or d' = d - 1).
Inv(pr, d, b, b1' : bool, x1', high1 : bool, low1, b2' : bool, x2', high2 : bool, low2) :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchTT(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  high1 and b1 and (x1 >= low1 and !b1' and x1' = x1 or
                    x1 < low1 and b1' and x1' = x1) or
  !high1 and b1 and (b1' and x1' = x1 + 1 or
                     !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  FN_R_sel(pr, x2, high2 : bool, low2, c),
  high2 and b2 and (x2 >= low2 and !b2' and x2' = x2 or
                    x2 < low2 and b2' and x2' = x2) or
  !high2 and b2 and (c = 0 and b2' and x2' = x2 + 1 or
                     c <> 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2.

b1 or pr <> x1 :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchTF(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  b2.
b2 :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  SchFT(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  b1 or pr <> x1.
SchTF(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
SchFT(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
SchTT(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2) :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2), b1 or pr <> x1 or b2.
-b <= d and d <= b and b >= 0 :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2), b1 or pr <> x1, b2.

x1 = x2 :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  !b1 and pr = x1 (* if the prophecy is correct *), !b2.

WF_R2(pr, x2, high2 : bool, low2, pr, x2', high2 : bool, low2) :-
  Inv(pr, d, b, b1 : bool, x1, high1 : bool, low1, b2 : bool, x2, high2 : bool, low2),
  !b1 and pr = x1 (* if the prophecy is correct *),
  b2, FN_R_sel(pr, x2, high2 : bool, low2, c),
  high2 and x2 < low2 and x2' = x2 or
  !high2 and c = 0 and x2' = x2 + 1.
