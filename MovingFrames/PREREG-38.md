# Pre-registration · phase 38 (measured): a canonical Lagrangian for every very even class

Written 2027-01-01 at a22ab619a, before the census is run, under the open
goal. This cycle is measured only. A Lean proof needs its own cycle.

## Why a new object

For p(N) a polynomial with lowest nonzero degree v, the image of p(N) on a
Jordan chain of size s has dimension max(s − v, 0). A Lagrangian image
needs dimension s/2 on every chain. So when the part sizes differ, as in
[4,4,2,2], no power or polynomial of N has a Lagrangian image. Phases
35–36 cannot extend this way.

## Candidate

L(N) = Σᵢ (im Nⁱ ∩ ker Nⁱ). It is built from N by lattice operations only,
so X N X⁻¹ = N′ implies X L(N) = L(N′). On a chain of size 2s it is
im Nˢ, of dimension s.

## Predictions (over 𝔽₁₁₃, seed 113113)

* **P49:** for every very even partition of 2n ∈ {8, 12, 16}, L(N) is
  isotropic of dimension n.
* **P50:** for 40 random orthogonal Y per class, dim(L(Y N Y⁻¹) ∩ L(N)) ≡ n
  (mod 2) iff det Y = 1. Family criterion used, classical and not
  re-proved: two Lagrangians lie in the same family iff their
  intersection has dimension ≡ n mod 2.
* **P51, negative control:** for every orthogonal, non-very-even
  partition of 8 and 12, dim L(N) < n.

Consequence if P49–P50 hold: every very even class splits under SO, with
the family of L(N) as the separating invariant. This is classical
(Gerstenhaber; Collingwood–McGovern §5.1). It is measured here for the
programme's own construction, not claimed as new.

## Kill

If any very even class gives dim L ≠ n, or a non-isotropic L, or a parity
that does not track det Y, then L(N) is retired as the invariant and the
failing class is recorded.

## Outcome (recorded after the run)

* **P49 held** for all 11 very even classes of 2n ∈ {8, 12, 16},
  including the mixed classes [4,4,2,2], [6,6,2,2] and [4,4,2,2,2,2].
* **P50 held:** 40/40 per class. The parity of dim(L(YNY⁻¹) ∩ L(N)) − n
  equals det Y every time. An incorrect intersection routine would agree
  only about half the time.
* **P51 held:** every orthogonal class of 8 and 12 with an odd part, or
  with an even part of odd multiplicity, gives dim L < n.
* Status: MEASURED over 𝔽₁₁₃ at one seed. Not proved. The Lean route
  would be: (i) L(N) is transported by conjugation, which is formal;
  (ii) L(N) is Lagrangian for very even N, which needs Jordan chains,
  absent from Mathlib; (iii) the intersection-parity criterion for the two
  families, also absent. (ii) is the expensive part.
* Kill not triggered. L(N) stays as the candidate invariant.
