# Pre-registration · phase 185: is β > 1 an estimator artefact? (prediction)

Written 2027-01-02 at 167df69b4. The pipeline in
[eisenstein_ram.py](eisenstein_ram.py) (cells, c per cell, grid fit) has not
been checked on data with a known exponent.
[eisenstein_sim.py](eisenstein_sim.py) keeps the real d, ω and L of the
§182 range (6.4·10⁸ < d ≤ 8·10⁸, 1.6·10⁷ d) but redraws every Eisenstein
bit with P(E) = 1/3 − 0.143·exp(βL)·d^{−1/6}. Here β is the true exponent;
A = 0.143 is the §182 fitted value. Seeds are 1, 2 and 3.

* **P314 (no bias):** for true β = 1, each seed's fitted β is within 2
  half-widths of 1, and their mean is within 0.1 of 1.
* **P315:** for true β = 1.28, the fitted β is within 2 half-widths of 1.28
  (seed 1).
* If P314 fails with fitted β near 1.25, the excess is an artefact, and
  §175–§184 are reinterpreted.

## Outcome (recorded after the run)

* **P314 failed as worded:** seed 1 gave 0.800 (−2.2 half-widths); seeds 2
  and 3 gave 1.060 and 1.000; the mean of the three is within 0.1.
* **P315 failed:** 1.115 against 1.28 (−2.06 half-widths; same random stream
  as seed 1).
* Exploratory: over 15 seeds at β = 1, the mean is 0.963 ± 0.021 and the SD
  is 0.083.
