# Pre-registration · phase 162: does the v₃ dose survive within the rank-jump cell? (prediction)

Written 2027-01-02 at 086bb3ada, on the §159–§160 data (10⁶ < d ≤ 9·10⁶).
The split by (v₃(h(−3d)) = 1 or ≥ 2) × (3 | h(d)) has not been computed.
§161 guessed that the prime step (§157) arises because, for primes, more
factors of 3 bring no further rank jump
([eisenstein_jump_v3.py](eisenstein_jump_v3.py)).

* **P274 (primes):** in the rank-jump cell (3 ∤ h(p)), the v₃ ≥ 2 and v₃ = 1
  shares agree within 2 SE.
* **P275 (all d):** in the rank-jump cell (3 ∤ h(d)), the v₃ ≥ 2 share is
  lower than the v₃ = 1 share by more than 2 SE. That means the all-d slope
  of §158 is not explained by the real 3-torsion mix.

## Outcome (recorded after the run)

* **P274 held:** +0.0009 (+0.18 SE).
* **P275 failed:** −0.0043 (−1.80 SE).
* Exploratory, post hoc: for all d with 3 | h(d), v₃ ≥ 2 minus v₃ = 1 is
  −0.0098 (−3.01 SE). For primes it is −0.25 SE.
