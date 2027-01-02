# Pre-registration · phase 135: the unit's square class in ℤ[√d] (proof)

Written 2027-01-02 at 58a1b97d7, before any Lean is written. §134's exact
step (ε² is a non-square in G at inert p, a square at split p) was checked
numerically with 0 exceptions, but not proved.

* **P223:** `Phase135.lean` proves, for odd p, any commutative ring A of
  characteristic p and any φ : ℤ[√d] → A:
  `pow_succ_norm_inert` ((d mod p)^{(p−1)/2} = −1): φ(x)^{p+1} = φ(x·x̄);
  `unit_sq_inert`: if x·x̄ = −1, then (φ(x)²)^{(p+1)/2} = −1;
  `unit_sq_split` ((d mod p)^{(p−1)/2} = 1, φ(x) a unit):
  (φ(x)²)^{(p−1)/2} = 1.
* Budget: at most 5 failed compiles.

Kill: budget exhausted.

## Outcome (recorded after the proof)

* **P223 held:** all three theorems, standard axioms, 0 failed compiles.
