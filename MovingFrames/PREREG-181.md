# Pre-registration · phase 181: the two factors of r(p) (prediction)

Written 2027-01-02 at 9bc91a2ae. Up to 1 + O(1/p) factors, r(p) is
(1+x)²(1−x) with x = p^{−1/3}. So βL ≈ 2βU + βV, where U = Σ log(1+x) and
V = Σ log(1−x). With the exponents on U and V free (a, b), the
Taniguchi–Thorne shape predicts a − 2b = 0. If the exponent β ≈ 1.25 really
comes from a different local ratio, for example one with another power of
(1−x), then a − 2b ≠ 0 ([eisenstein_ab.py](eisenstein_ab.py);
[eisenstein_ram.c](eisenstein_ram.c) with T = −4, earlier modes unchanged).

Disclosure: the smoke run on d ≤ 4·10⁵ gave a − 2b = +0.66 ± 0.22
(+2.9 SE), with a = 0.46 ± 1.04 and b = −0.10 ± 0.55. The curvature SE on
25 cells may be unreliable. Fresh range: 4.4·10⁸ < d ≤ 5.2·10⁸.

* **P305:** |a − 2b| < 2 SE, i.e. Taniguchi–Thorne's relative weighting of
  (1+x) and (1−x) holds.
* Also reported: the best (a, b), and the implied powers of (1+x) and (1−x)
  as a/β and b/β, where β comes from the one-parameter fit.

## Outcome (recorded after the run)

* **P305 failed:** a − 2b = +0.330 ± 0.059. The test was invalid: W(p) is
  not negligible at small p (0.103 at p = 5). The two-parameter fit
  (χ² 31.2) is worse than the one-parameter fit in L (30.6).
* Exploratory, post hoc: the three-factor fit gives a = 2.52, b = 1.27,
  w = 1.13, χ² 30.0.
