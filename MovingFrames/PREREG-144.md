# Pre-registration · phase 144: is the 1/p heuristic short for unit-Wieferich primes? (prediction)

Written 2027-01-02 after phase 143, before any search in these rings.
§142–§143 pooled 108 hits against λ = 137.3 over 56 rings. The shortfall is
concentrated below 10⁶, and the hypothesis was formed post hoc.

Rings: every squarefree 51 ≤ d ≤ 3000 not used in §143 (about 1,800 rings).
u is the norm-one unit from Pell's equation. Search 5 ≤ p < 10⁶, p ∤ d
([lw_units.c](lw_units.c), [unit_wieferich_many.py](unit_wieferich_many.py)).
The program prints λ_d = Σ 1/p per ring.

* **P240:** the pooled ratio K/λ is within 3 SE (SE = 1/√λ) of 1. If so, the
  §143 shortfall is retired as chance. If K/λ < 1 − 3 SE, the shortfall is
  real and the heuristic needs a correction. Both outcomes are reported.
* Also reported, not registered: the ratio by band [5, 10²), [10², 10⁴),
  [10⁴, 10⁶), and by the class of p (split or inert).

## Outcome (recorded after the run)

* **P240 held:** 1,767 rings, 3,415 hits against λ = 3,486.74, ratio 0.9794
  (−1.22 SE). The §143 shortfall is retired as chance.
* Bands: −0.55, −0.36, −1.40 SE; split −0.64, inert −1.07 SE (not registered).
