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
