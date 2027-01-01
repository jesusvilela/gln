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

## Outcome (recorded after the run)

* **P128 held:** `square_law_seven`, by the pre-registered route. No
  hypotheses beyond p prime and p ≡ 7 mod 8.
* **P129 held** (stretch): `square_law_one`, modulo π. This needed
  `lift_pi`, copied out of Phase 67's inline proof into a lemma.
* Failed compiles: seven. For P128: a missing import and a wrong
  linear-combination coefficient; a rewrite in the wrong direction; a
  `decide` on a goal with a `Fact` variable; and the residue 0 case, which
  is false without p ≠ 5 (so `five_square_iff` got that hypothesis); plus
  one `clear` failure. For P129: the block copied from Phase 67 was
  mis-indented, a missing `Nontrivial`, a wrong lemma name, and two
  rewrites. The final file has no `sorry` and uses standard axioms only.
* Phase 73 is not in the Lean loop of check.sh, as it has no Lean file.
