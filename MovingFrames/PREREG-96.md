# Pre-registration · phase 96: no congruence law for eighth powers (measured)

Written 2027-01-02 at db53dfe95, before the split by residue class.
§89 saw the eighth-power bit (ℓ = 5) at about 1/2 by (p mod 32, p mod 5).
If ℚ(i, z^{1/8}) is non-abelian over ℚ, no congruence condition decides
it. That is expected, not proved here.

* **P161:** for ℓ = 5, p < 5·10⁷ with 8 | B and z a fourth power: in
  every residue class of p mod 800 = 32·25 with at least 200 primes, the
  proportion of eighth powers is within 4 sd of 1/2, and the
  chi-square over those classes has p-value > 0.001.
* **P162 (control):** the same code run on the fourth-power bit (4 | B,
  z a square) finds classes mod 80 with proportion exactly 0 or 1 (§90).

Kill: a class outside 4 sd, or chi-square p < 0.001, reported as a
candidate octic congruence.

## Outcome (recorded after the run)

* **P161 held:** max |z| = 1.36 over 10 classes; χ² = 5.0 on 10 df,
  p ≈ 0.89.
* **P162 held:** the fourth-power bit is deterministic in all four
  classes mod 80.
* Only 10 classes mod 800 are admissible, since p ≡ ±1 mod 32 and the
  quartic law fix p's class; this was not anticipated in the wording.
