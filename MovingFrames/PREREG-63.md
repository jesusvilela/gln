# Pre-registration · phase 63: the ray depth bound is sharp infinitely often

Written 2027-01-01 at 05de7409b, before the proof.

§21 and §24 prove: if M is prime to 5 and 4·5^B < M², the ray labels mod M
separate (2+i)^k from every other ideal of norm 5^k for all k ≤ B. README
§24 says the bound "is attained for small moduli … For larger M it is very
loose". That sentence rested on a list the control truncated to its first
eight entries (48 was cut off, not absent).

Write (2+i)^j = a_j + b_j i and M_j = 2·max(|a_j|, |b_j|).

* **P106:** for every j ≥ 1, M_j is prime to 5, 4·5^(j−1) < M_j², and the
  labels of (2+i)^j and (2−i)^j mod M_j are equal. With §24 this makes the
  collision depth of M_j exactly j = B + 1: the bound is attained.
* **P107:** the M_j are unbounded, so the bound is attained for infinitely
  many moduli. (M_1, …, M_6) = (4, 8, 22, 48, 82, 234).

Reason: a_j² + b_j² = 5^j, so max² ≥ 5^j/2 and M_j² ≥ 2·5^j > 4·5^(j−1);
(2+i)^j ± (2−i)^j is 2a_j or 2b_j i, so M_j divides it, giving
(2−i)^j ≡ ∓(2+i)^j.

Control: recompute r(M) exactly for M_j, j ≤ 12, and list every tight
modulus up to 2000 with its source. Predicted: r(M_j) = j for all j ≤ 12.
Measured only: the fraction of moduli ≤ 2000 that are tight.
Kill: r(M_j) ≠ j for some j.

Scope: this is sharpness of one bound on one family. It says nothing about
typical M, whose depth the control shows is usually far larger.

## Outcome (recorded after the run)

* **P106 held:** `bound_sharp`, `depth_exact`. **P107 held:**
  `sharp_unbounded`. Standard axioms only.
* Control `sharp_control.py`: r(M_j) = j for j = 1 … 12. Measured: 25 of
  1599 moduli up to 2000 are tight, 8 of them in the family. Kill not
  triggered.
* The README sentence calling the bound very loose for large M was
  corrected.
* Failed compiles: two. A numeral cast, and an unboundedness step that
  used depth N where 2N was needed.
