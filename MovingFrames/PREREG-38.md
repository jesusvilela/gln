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
