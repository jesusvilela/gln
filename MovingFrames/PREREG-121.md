# Pre-registration · phase 121: the inert quartic reduction at every inert prime (proof)

Written 2027-01-02 at 9a1fbbe3c, before any Lean is written. README and
the Lean files were searched first: Phase 94's `quartic_inert` needs
p ≡ 15 mod 16, and no general version exists.

* **P196:** `Phase121.lean` proves, for every prime p ≡ 3 mod 4, p ≠ ℓ, and
  g with gḡ = ℓ: with x = g mod p, y = ḡ mod p and z = y·x⁻¹
  (`Ring.inverse`, as in §116),
  z^B = 1 ↔ x^((p²−1)/4) = 1, where B = (p+1)/4.
  So at every inert prime, including p ≡ 7 mod 16 and B odd, the
  fourth-power bit of z is the quartic character of g in F_{p²}.
* Budget: at most 5 failed compiles.

Kill: budget exhausted.

## Outcome (recorded after the proof)

* **P196 held:** `quartic_inert_all`, with the standard axioms.
* 1 failed compile (a `set` hid an expression from `rw`).
