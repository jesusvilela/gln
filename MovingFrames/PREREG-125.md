# Pre-registration · phase 125: maximal depth in ℤ[ω] (prediction)

Written 2027-01-02 at 369d36af6, before any ℤ[ω] depth data. The archive
has no Eisenstein depth work (ℤ[ω] first appears in §123).

**Quantity.** g = a+bω, ℓ = N(g); for a prime p ∤ 6ℓ, n = p − ε (ε ≡ p mod 3),
z = ḡ/g in the cyclic group G of order n, μ₆ ⊂ G. Maximal depth: z
generates G/μ₆, i.e. z^{n/(6q)} ∉ μ₆ for every prime q | n/6.

**Model** ([eisenstein_model.py](eisenstein_model.py), derived a priori).
Obstruction at 2 iff 4 | n and (ℓ/p) = 1 (square law); at 3 iff 9 | n and
εp is a cube mod ℓ (§123); at ℓ iff ℓ | n and z is an ℓ-th power
(probability 1/ℓ); at q ≥ 5, q ≠ ℓ, Artin factors 1 − 1/(q(q−1)). The 2, 3
and ℓ events are averaged exactly over p mod 36ℓ. The same recipe
reproduces the known ℤ[i] constant C_ℓ to six digits for ℓ = 5, 13, 17.

* **P201:** for 3+ω, 4+ω, 5+2ω, 7+3ω (ℓ = 7, 13, 19, 37) the proportion
  with maximal depth over 7 ≤ p < 2·10⁷ is within 3 SE of 0.605626,
  0.600259, 0.599207, 0.598554.
* **P202 (discriminating):** the unentangled model P·(3/4)(8/9)(1 − 1/(ℓ(ℓ−1)))
  = 0.598329 is off by more than 3 SE for ℓ = 7 (predicted gap 16.8 SE).
  For ℓ = 13, 19, 37 the gaps are 4.4, 2.0, 0.5 SE, so only ℓ = 7 is a
  decisive test.

Kill: P201 outside 3 SE for any g, or P202 failing.

## Outcome (recorded after the run)

* **Deviation:** before the full run, a smoke test on p < 2·10⁵ for 3+ω
  was printed (0.611346, +1.57 SE). It lies inside the registered range.
  Nothing was changed after it.
* **P201 held:** +0.34, +0.32, +0.69, −0.04 SE (1,270,603 primes each).
* **P202 held:** unentangled model off by +17.17 SE at ℓ = 7 (also +4.76,
  +2.71, +0.47 SE for ℓ = 13, 19, 37, close to the predicted gaps).
