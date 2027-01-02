# Pre-registration · phase 120: the joint model on held-out pairs (prediction)

Written 2027-01-02 at 45cd5920e, before the runs. §119's formula
D = ½F + ⅛F/(f(ℓ₁)f(ℓ₂)) was tested on one pair. Held-out pairs:

* **P194:** (2+i, 1+4i), ℓ = 5 and 17: D = 0.375773. On p < 2·10⁷ the
  observed proportion is within 3 SE.
* **P195:** (2+3i, 2+5i), ℓ = 13 and 29: D = 0.372694. Within 3 SE on the
  same range.

Kill: either outside 3 SE.

## Amendment (before any run)

The D values above were typed wrongly, not copied from the computation.
The formula, evaluated by the same code as §119, gives **0.376242**
(ℓ = 5, 17) and **0.369474** (ℓ = 13, 29). The independence values are
0.320561 and 0.315453. These correct values are the predictions; the
formula is unchanged. No data for these pairs had been computed at the
time of this amendment.

## Outcome (recorded after the run)

* **P194 held:** 0.37665 vs 0.376242, +0.94 SE.
* **P195 held:** 0.36986 vs 0.369474, +0.91 SE.
