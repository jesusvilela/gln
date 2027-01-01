# Pre-registration · phases 22–24

Written 2027-01-01 before any proof of this cycle, at 8846f8c70.
The user chose this item from the open list of phases 19–21.

## Question

Phase 21 separates the two places above 5 in ℤ[i] with ray labels, but on
generators. Can the labels be made a genuine function on `Ideal ℤ[i]` and
fed into Phase 18's `finite_factor`, so that one chain multiplicity is
recovered from ray-twisted comparisons alone?

## Predictions

**P22 · the fibre.** ℤ[i] carries the instances `Fibre` needs:
Dedekind, free and finite over ℤ of rank 2, infinite. The family
P 0 = (2+i), P 1 = (2−i) is a `Fibre GaussianInt (Fin 2) 5`, and
both places have absolute norm 5.

**P23 · ideal labels.** Define q_M(I) as the ray label of a generator of
I when it is invertible modulo M, and 1 otherwise. Then q_M(span{x})
equals the Phase 21 label of x for every x invertible modulo M. On the
fibre's monomials, q_M is the monomial in the two place labels.

**P24 · recovery.** If M is prime to 5 and 4·5ᴮ < M², q_M satisfies the
separation premise of `finite_factor` at every exponent k ≤ B. Hence
equal ray-twisted tails at depths m, m+1, m+2 recover the number of
chains of length m+1, given profile bounds by B. For B = 2 the smallest
admissible M prime to 5 is 11. An exact control enumerates all ideals of
norm 5ᵏ, k ≤ 2, by generators up to units. It predicts exactly k+1 ideals
per norm and pairwise distinct q_11 labels against the target.

## Kill and fallback conditions

* If the ℤ-module instances cannot be built from a coordinate
  equivalence, the cycle stops at P23 on generators.
* Convention, declared now: q_M is 1 on ideals not prime to M. The
  twisted series in the hypotheses therefore differ from the Hecke
  L-series at the Euler factors of primes dividing M. This convention is
  reported, not hidden.
* Out of scope: deriving any twisted comparison, continuity of idele-class
  characters, and fields with infinite unit groups.

## Outcome (recorded after the runs)

* P22 held. `fibre`, `norm_place` and `split` in Phase22.lean.
* P23 held. `idealLabel_span` and `idealLabel_mono` in Phase23.lean.
* P24 held. `ray_sep`, `ray_factor` and `ray_count` in Phase24.lean.
  `eleven` checks the admissibility of M = 11 for B = 2.
* Control: k+1 ideals of norm 5ᵏ for k ≤ 6, no collisions up to the
  proved depth at M = 11, 13, 26 and 101. At M = 11 the first collision
  is at depth 3, so the bound is attained there.
* A first run of the control failed. The script reduced a generator
  modulo 10⁹ before computing labels, a bug in the control and not in
  the proof. The fixed script multiplies exactly. Both runs are recorded.
* No fallback was used.
