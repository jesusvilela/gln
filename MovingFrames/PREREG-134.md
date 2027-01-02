# Pre-registration · phase 134: a closed-form constant for ℤ[√2] (prediction)

Written 2027-01-02 at 39b7c6b33, before any run on these g or this range.

**Derivation** (heuristic, Artin–Kummer type). Inert p: N(ε) = −1 forces
ε² to be a non-square in G, so H_p absorbs the 2-part of G. Split p: ε² is
a square; the 2-part of G/H_p is nontrivial iff p ≡ 1 mod 8, and then the
square law obstructs iff (N(g)/p) = 1. Each odd q contributes
1 − 1/(q²(q−1)), entangled with the 2-part at q = ℓ = |N(g)|. So

  C(N) = E_{p mod 8ℓ}[(1 − A₂)(1 − [ℓ | n]/ℓ²)] · ∏_{q odd, q ≠ ℓ}(1 − 1/(q²(q−1)))

([real_constant.py](real_constant.py)). A post-hoc consistency check on the
phase 133 data (already seen, so not a test): +0.25 to +1.1 SE.

* **P221:** for g = 1+2√2, 1+3√2, 9+2√2, 11+4√2, 11+3√2, 13+4√2
  (N = −7, −17, 73, 89, 103, 137), the maximal share over
  10⁷ ≤ p < 4·10⁷ is within 3 SE of C = 0.814148, 0.813777, 0.813752,
  0.813752, 0.813752, 0.813752.
* **P222 (exact):** 2 | [G : H_p] iff p ≡ 1 mod 8, with 0 exceptions over
  the same primes (a statement about ε alone).
* **Discrimination:** the closest alternative 2-factors, 1 and 3/4, would
  give about 0.930 and 0.697, more than 50 SE away. The ℓ-entanglement
  (0.814148 vs 0.813752 at ℓ = 7) is about 1.4 SE and is not resolved.

Kill: P221 or P222 failing.

## Outcome (recorded after the run)

* **P221 held:** +0.69, +0.31, +0.05, +0.56, −0.14, −0.11 SE
  (SE 0.000293, 1,769,075 primes each).
* **P222 held:** 0 exceptions for each of the six g.
