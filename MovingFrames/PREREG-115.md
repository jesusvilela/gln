# Pre-registration · phase 115: the square law at every odd prime (proof)

Written 2027-01-02 at 7c74b3114, before any Lean is written. §114 needs
8 | p ∓ 1 because it is phrased as a collision at depth (p ∓ 1)/8. The
squareness of z itself needs no such condition, and §103's rule
"ρ/r = 4 when (ℓ/p) = −1" uses it at every p.

* **P189:** `Phase115.lean` proves, for every prime ℓ ≡ 1 mod 4, every g
  with gḡ = ℓ, and every odd prime p ≠ ℓ:
  (a) p ≡ 3 mod 4: mk ḡ^((p+1)/2) = mk g^((p+1)/2) mod p ↔ IsSquare (p : ZMod ℓ);
  (b) p ≡ 1 mod 4: q ḡ^((p−1)/2) = q g^((p−1)/2) mod π ↔ IsSquare (p : ZMod ℓ),
      for the π of `pi_setup`.
  With §106 this gives: z is a square in its group iff p is a square mod ℓ.
* Budget: at most 6 failed compiles. Standard axioms only.

Kill: budget exhausted without (a) and (b).

## Outcome (recorded after the proof)

* **P189 held:** (a) `square_all_inert`, (b) `square_all_split`, both with
  [propext, Classical.choice, Quot.sound].
* 0 failed compiles.
