# Pre-registration · phase 74: the square law in Lean

Written 2027-01-01 at 3c2b2f7ba, before the proof. §73 measured the square
law and gave an informal proof.

* **P128:** for a prime p ≡ 7 mod 8, the labels of (2+i)^j and (2−i)^j
  collide mod p at j = (p+1)/8 iff p ≡ ±1 mod 5. Equivalently,
  r(p) | (p+1)/8 iff p ≡ ±1 mod 5.
  Route: in the domain ℤ[i]/p with x = 2+i and y = 2−i, collision ⇔
  y^(4j) = x^(4j) (Phase 68's `collides_four` one way, the factorisation
  of t⁴ − 1 the other). Multiplying by x^(4j) and using x^p = y and xy = 5
  turns this into 5^(p/2) = 1. Then Euler's criterion and quadratic
  reciprocity with 5 (Mathlib).
* **P129 (stretch):** the same for p ≡ 1 mod 8, with j = (p−1)/8, by
  working modulo a prime π above p as in Phase 67. It may be deferred;
  that counts as a non-result, not a kill.

Kill: P128 needs hypotheses beyond p prime and p ≡ 7 mod 8.
Measured side: `bound_density.py` already asserts the law below 2·10⁵.
