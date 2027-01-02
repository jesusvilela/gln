# Pre-registration · phase 119: maximal depth for two ℓ at once (prediction)

Written 2027-01-02 at 6636132b5, before the run. README and RAY_DEPTH.md
were searched first: there is no joint study of two ℓ. This is a
multi-variable Artin-type question (classical in kind), so no novelty is
claimed.

g₁ = 2+i (ℓ = 5) and g₂ = 2+3i (ℓ = 13) share the same B = (p∓1)/4.
Model:
* each odd q | B makes z₁ and z₂ q-th powers independently, with
  probability 1/q each, so q costs (2q−1)/(q²(q−1));
* B even needs (5/p) = (13/p) = −1, and then 5 ∤ B and 13 ∤ B.

  D = ½F + ⅛ F / (f(5) f(13)),  F = ∏_{q≥3} f(q),  f(q) = 1 − (2q−1)/(q²(q−1)).

Numerically F = 0.589398 and **D = 0.376671**. Treating the two ℓ as
independent would give C₅·C₁₃ = 0.320855.

* **P192:** the proportion of primes p < 2·10⁷ (p ∉ {5, 13}) with
  r₅(p) = B and r₁₃(p) = B is within 3 SE of 0.376671.
* **P193:** it is more than 10 SE from the independence value 0.320855.

Kill: P192 outside 3 SE.

## Outcome (recorded after the run)

* **P192 held:** 0.37699 vs 0.37667, +0.74 SE (1,270,604 primes).
* **P193 held:** the independence value is +130.6 SE away.
