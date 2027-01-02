# Pre-registration · phase 101: the quartic law for 8 | p ∓ 1 (derived, then checked)

Written 2027-01-02 at 1d8ec04b7, before the check.
The derivation of QUARTIC_LAW.md needs only 8 | p − ε. The unit factors
(±1/π)₄ and (i/p)₄ are 1, and the reciprocity signs are +1. So:

* **P170:** for the twelve split ℓ of §90/§91 and every prime p < 10⁶ with
  p ≡ ε = ±1 mod 8 and p ≠ ℓ: z = g/ḡ is a fourth power in its cyclic
  group G of order 4B (z^B = 1 in ℤ[i]/p) iff εp is a fourth power mod ℓ.
  No exceptions.

This explains P169 of §100: at p ≡ 9 mod 16, p ≡ 1 mod 5, p is a fourth
power mod 5.
Kill: any exception.

## Outcome (recorded after the run)

* **P170 held:** 0 exceptions in 470,647 cases, with every class
  p mod 16 ∈ {1, 7, 9, 15} covered.
