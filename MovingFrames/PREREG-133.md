# Pre-registration · phase 133: depth modulo units in ℤ[√2] (prediction)

Written 2027-01-02 at 96c9f8073, before any z is computed. The archive has
no real quadratic work; README §20 and §24 note that rings with infinitely
many units are untreated.

**Quantity.** ℤ[√2], ε = 1+√2. G is the norm-one group mod p (cyclic, of
order n = p − (2/p)). H_p = ⟨−1, ε²⟩ is the image of the norm-one units,
with |H_p| = lcm(2, ord ε²), computed exactly per prime from ε alone. r is
the order of z = ḡ/g in G/H_p, and m = n/|H_p|.

**Model** ([real_depth.py](real_depth.py) `model`). z is uniform in G given
the square law (z is a square iff (N(g)/p) = 1, proved for d = 2 in §131),
pushed to G/H_p. Values for 3 ≤ p < 10⁷ (664,577 primes):

| g | N(g) | mean r/m | maximal |
|---|---|---|---|
| 3+√2 | 7 | 0.883384 | 0.814427 |
| 5+2√2 | 17 | 0.883099 | 0.813912 |
| 5+√2 | 23 | 0.883254 | 0.814213 |
| 7+3√2 | 31 | 0.883225 | 0.814164 |
| 7+2√2 | 41 | 0.883240 | 0.814163 |

* **P217:** for each g, the observed mean r/m and the observed maximal
  proportion lie within 3 SE of these values.
* **Not discriminating:** the model without the square-law conditioning
  differs by at most about 1 SE here. So this tests whether z is
  independent of the unit group H_p, not the square law.

Kill: any of the ten comparisons outside 3 SE.

## Outcome (recorded after the run)

* **P217 held:** mean +0.41, +1.23, +0.35, −0.53, +0.54 SE; maximal
  +0.02, +0.81, +0.14, −0.60, +0.20 SE.
* The check.sh smoke line prints a 17,982-prime version (p < 2·10⁵); it was
  run once before the full run as a code check of `model` mode only.
