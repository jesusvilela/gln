# Pre-registration · phase 122: the split quartic reduction at every split prime (proof)

Written 2027-01-02 at a59b2644f, before any Lean is written. The archive
has only Phase 95 (p ≡ 1 mod 16, phrased as a collision). The §92
reduction (g mod π / p)₂ = (ℓ/p)₄ was checked numerically, not proved.

* **P197:** `Phase122.lean` proves, for every prime p ≡ 1 mod 4 with
  p ≠ ℓ, π from `pi_setup`, and g with gḡ = ℓ: with x = g and y = ḡ mod π,
  z = y·x⁻¹ and B = (p−1)/4,
  z^B = 1 ↔ x^((p−1)/2) = ℓ^((p−1)/4) mod π.
* Budget: at most 5 failed compiles.

Kill: budget exhausted.

## Outcome (recorded after the proof)

* **P197 held:** `quartic_split_all`, standard axioms, 0 failed compiles.
  The exponent is stated as 2·B, which equals (p−1)/2 since 4 ∣ p − 1.
