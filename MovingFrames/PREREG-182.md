# Pre-registration · phase 182: confirming the three-factor proportions (prediction)

Written 2027-01-02 at 945c3c17c. §181's exploratory repair found the three
factors of r(p) entering in the Taniguchi–Thorne proportions. The fit is now
part of [eisenstein_ab.py](eisenstein_ab.py): c = A·exp(aU + bV + wW), with
SEs from the χ² Hessian. On the §181 data (seen) it gives a − 2b =
+0.02 ± 0.47 and w − b = −0.20 ± 0.77, so power is limited. Fresh range:
6.4·10⁸ < d ≤ 8·10⁸ (about 1.6·10⁷ d; L never computed there). The
expected SEs are about 0.33 and 0.55: enough to catch a factor entering
with roughly 1.7 times its share, not subtle departures.

* **P306:** |a − 2b| < 2 SE.
* **P307:** |w − b| < 2 SE.
* **P308:** the one-parameter β exceeds 1 by more than 2 SE, where the SE
  comes from the Δχ² = 1 half-width of the §175 script on the same data.

## Outcome (recorded after the run)

* **P306 held:** +0.02 SE.
* **P307 held:** −0.09 SE.
* **P308 held:** β = 1.280 (1.200–1.360).
