# Pre-registration · phase 175: the factor-size test with power (prediction)

Written 2027-01-02 after §174, whose within-ω test was underpowered. Changes:
d-bins (4 equal-count bins by d) are added, so that the drift of c with d
(§167) cannot fake a slope through the correlation of L with d. The slope γ
uses one intercept per (ω, bin) ([eisenstein_ram.py](eisenstein_ram.py)
`--dbins 4`; with one bin it reproduces §174 exactly). Fresh range:
2·10⁷ < d ≤ 1.2·10⁸; no L values have been computed there. The expected SE on
γ is about 0.07. The model value is γ ≈ mean c, about 0.2.

* **P298 (model):** |γ − mean c| < 2 SE.
* **P299 (count only):** |γ| < 2 SE.
* If both hold, or neither, it is inconclusive, and the actual SE is reported.

## Outcome (recorded after the run)

* **P298 held:** γ = 0.274 ± 0.090 against 0.216.
* **P299 failed:** +3.04 SE from 0.
* Across cells β = 1.255 (1.185–1.320). The χ² at β = 1 is 120.6, against
  107.3 at the best fit.
