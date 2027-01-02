# Pre-registration · phase 187: does β drift toward 1 at large d? (prediction)

Written 2027-01-02 at 4eb161d1a. §186 gave β = 0.94 on (8·10⁸, 8.8·10⁸],
against a five-range mean of 1.21 ± 0.04. Fresh range:
1.1·10⁹ < d ≤ 1.18·10⁹, where neither the bits nor L have been seen
(§169 stopped at 1.09·10⁹). The pipeline is unchanged
([eisenstein_ram.py](eisenstein_ram.py), one d-bin).

* **P318 (constant β):** β exceeds 1 by more than one half-width, and it is
  within 2 half-widths of 1.21.
* **Kill for "β ≈ 1.2 at all scales":** β < 1 on this range as well. Two
  successive large-d ranges below 1 would favour a drift.

## Outcome (recorded after the run)

* **P318 held:** β = 1.140 (1.015–1.265). The kill did not fire.
