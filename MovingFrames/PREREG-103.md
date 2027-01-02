# Pre-registration · phase 103: predicting ρ(p)/r(p) for every ℓ (derived, then checked)

Written 2027-01-02 at ee95fd90f, before the check. The unit-order table
(§99) was measured for ℓ = 5 only.

Prediction, with v = v₂(4B) and s the largest j ≤ v such that z is a
2^j-th power in G: ρ/r = min(4, 2^{v−s}) (§100). s is determined by:
* (ℓ/p) = −1: s = 0, so ρ/r = 4.
* z a square but not a fourth power: s = 1, so ρ/r = 2 if v = 2 and 4 if
  v ≥ 3.
* z a fourth power with v = 2: s = 2, so ρ/r = 1. With v ≥ 3 it is left
  undetermined.

The fourth-power bit comes from §101 (v ≥ 3) or §102 (v = 2).

* **P173:** for all twelve g and p < 10⁶ (p ≠ ℓ, odd), whenever the
  rules above give a value, it equals ρ/r computed directly. No
  exceptions.

Kill: any exception.

## Outcome (recorded after the run)

* **P173 held:** 0 exceptions in 825,099 determined cases; 12.5%
  undetermined per g, as expected.
