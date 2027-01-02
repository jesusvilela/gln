# Pre-registration · phase 128: mean depth in ℤ[ω] and ℤ[√−2] (prediction)

Written 2027-01-02 at e239ee27b, before any z is computed. The archive's mean
depth work (§111–§112) is for ℤ[i] only and used an infinite-product model.

**Quantity.** E[r/m] over primes 7 ≤ p < 2·10⁷, p ≠ ℓ. Here m = n/u, u = 6
(ℤ[ω]) or 2 (ℤ[√−2]), and r is the order of z = ḡ/g in G/μ_u.

**Model** ([ring_mean.py](ring_mean.py) `model`, computed from p alone). For
each prime, z is uniform in G conditioned only on the laws: the square law
in both rings, and in ℤ[ω] the cubic law of §124. The expected r/m is then
an exact product of local factors for that n, averaged over the actual
primes. There is no fitted parameter. The comparison model drops the
conditioning (z uniform).

| g | ℓ | conditional | unconditional | gap (SE ≈ 0.00027) |
|---|---|---|---|---|
| 3+ω | 7 | 0.725978 | 0.721265 | 17 |
| 4+ω | 13 | 0.722731 | 0.721265 | 5.4 |
| 7+3ω | 37 | 0.721540 | 0.721265 | 1 |
| 1+√−2 | 3 | 0.693742 | 0.676790 | 60 |
| 3+√−2 | 11 | 0.677898 | 0.676790 | 4 |
| 3+2√−2 | 17 | 0.677311 | 0.676790 | 2 |

* **P208:** the observed mean is within 3 SE (observed SE) of the
  conditional model for all six g.
* **P209:** the unconditional model is off by more than 3 SE for 3+ω, 4+ω,
  1+√−2 and 3+√−2.

An implicit assumption is tested too: ℤ[√−2] has no fourth-power law and
neither ring has an ℓ-power law. Kill: P208 or P209 failing.

## Outcome (recorded after the run)

* **P208 held:** −0.19, −0.17, −0.53, +0.12, +0.63, +0.18 SE.
* **P209 held:** unconditional off by +14.68, +4.46, +49.49, +3.92 SE for
  the four registered g (also +0.33 and +1.72 SE for the others).
