# Pre-registration · phase 106: ρ/r = gcd(ρ, 4) in Lean (proof)

Written 2027-01-02 at 8e964cb64, before any Lean is written.

* **P176:** `Phase106.lean` proves, with only the standard axioms:
  (a) for x in any monoid with orderOf x = n and any m, k:
      x^(m·k) = 1 ↔ n / gcd(n, m) ∣ k;
  (b) the ℤ[i]/p version: in the setting of Phase 94's `coll_iff_pow_four`,
      Coll g p j ↔ n / gcd(n, 4) ∣ j, where n is the order of
      q(g)/q(ḡ); equivalently, the least collision depth is ρ / gcd(ρ, 4).
* Budget: at most 6 failed compiles. If (b) does not fit the Phase 94
  setting cleanly, (a) alone is reported and (b) is left open.

Kill: budget exhausted without (a).

## Outcome (recorded after the proof)

* **P176 held:** (a) `pow_mul_eq_one_iff` and (b) `coll_iff_order` and
  `coll_least`, all with [propext, Classical.choice, Quot.sound].
* 2 failed compiles (both on rewriting inside `Nat.gcd`), within the
  budget of 6.
