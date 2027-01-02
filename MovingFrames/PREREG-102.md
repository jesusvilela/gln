# Pre-registration · phase 102: the quartic bit when B is odd (derived, then checked)

Written 2027-01-02 at 393e9a24f, before the check.
For p ≡ ±3 mod 8, G has order 4B with B odd, so −1 is not a fourth power
in G and the choice of g matters: i·g negates z. Writing g = ε_g·g₀ with
g₀ primary, ε_g² = −1 iff b is odd (g = a+bi, ℓ odd). The unit factors are
now (−1/π)₄ = −1 (split, p ≡ 5 mod 8) and (ε_g/p)₄ = ε_g² (inert,
p ≡ 3 mod 8). The reciprocity signs are still +1. Derivation:

* **P171:** for the twelve (a, b) used so far and every prime p < 10⁶,
  p ≡ ±3 mod 8, p ≠ ℓ, with (ℓ/p) = 1: z is a fourth power in G
  (z^B = 1 in ℤ[i]/p) iff (εp)^{(ℓ−1)/4} ≡ (−1)^b mod ℓ, where
  p ≡ ε mod 4.
* **P172 (the sign matters):** replacing (−1)^b by +1 fails for every
  (a, b) with b odd, and for none with b even.

Kill: any exception to P171, or P172 failing.

## Outcome (recorded after the run)

* **P171 held:** 0 exceptions in 235,643 cases.
* **P172 held:** with sign +1 the statement fails in every case for
  b odd (2+i, 2+3i, 2+5i, 4+5i, 2+7i, 4+9i) and in none for b even.
