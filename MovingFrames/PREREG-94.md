# Pre-registration · phase 94: the inert quartic reduction in Lean

Written 2027-01-01 at de752adac, before the proof.

* **P159:** for a prime p ≡ 15 mod 16, a prime ℓ ≠ p and g·ḡ = ℓ: a
  collision mod p at depth (p+1)/16 holds iff g^{(p²−1)/4} ≡ 1 mod p.
  This is the reciprocity-free half of the inert case of QUARTIC_LAW.md.
  Route: collision at j iff y^{4j} = x^{4j}, by `fourth_reach` and
  u⁴ = 1. Then y = x^p (`frob_three`), and x ≠ 0 cancels in the
  domain ℤ[i]/p.

Kill: extra hypotheses needed.
