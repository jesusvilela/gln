# Pre-registration · phase 114: the square law for every ℓ in Lean (proof)

Written 2027-01-02 at 7f2c5ba54, before any Lean is written. Phase 74
proved the square law only for g = 2+i (ℓ = 5).

* **P188:** `Phase114.lean` proves, for every prime ℓ ≡ 1 mod 4, every g
  with gḡ = ℓ, and every prime p ≡ 7 mod 8 with p ≠ ℓ:
  Coll g p ((p+1)/8) ↔ IsSquare (p : ZMod ℓ). The proof runs Phase 94's
  quartic_inert pattern with 16 → 8: x^{(p²−1)/2} = ℓ^{(p−1)/2},
  followed by Euler's criterion and Mathlib's quadratic reciprocity.
* **Stretch (not required):** the split case p ≡ 1 mod 8 via Phase 95's
  π setup.
* Budget: at most 8 failed compiles in total. Standard axioms only.

Kill: budget exhausted without P188.

## Outcome (recorded after the proof)

* **P188 held:** `square_law_inert`, with the reduction `square_inert`.
* **Stretch achieved:** `square_law_split`.
* 2 failed compiles (a missing Nontrivial instance, then the direction of
  the reciprocity rewrite), within the budget of 8. Standard axioms only.

## Post-publication correction (§118)

Both theorems restate §78 (gen_square_law_seven and gen_square_law_one, with split_square_iff).
