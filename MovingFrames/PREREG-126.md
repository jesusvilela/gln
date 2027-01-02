# Pre-registration · phase 126: a third ring, ℤ[√−2] (prediction and control)

Written 2027-01-02 at 6a983866d, before any ℤ[√−2] data. The archive has
no ℤ[√−2] work. Principle under test (§113, §123–§125): a power law for
z = ḡ/g appears exactly when the root of unity lies in the ring. ℤ[√−2]
has units ±1 only, so only the square law should exist.

Setup: g = a + b√−2, ℓ = a² + 2b² prime, p ∤ 2ℓ prime, ε = (−2/p),
n = p − ε, z in the cyclic group G of order n, maximal depth = z generates
G/{±1}. Model ([eisenstein_model2.py](eisenstein_model2.py)): obstruction
at 2 iff 4 | n and (ℓ/p) = 1; at ℓ with probability 1/ℓ when ℓ | n; Artin
factors at every other odd q. Averaged exactly over p mod 8ℓ.

* **P203:** for g = 1+√−2, 3+√−2, 3+2√−2, 1+3√−2, 3+4√−2
  (ℓ = 3, 11, 17, 19, 41), the maximal-depth proportion over 5 ≤ p < 2·10⁷
  is within 3 SE of 0.598329, 0.562649, 0.561624, 0.561482, 0.561048.
* **P204:** the unentangled model F·(3/4)(1 − 1/(ℓ(ℓ−1))) is off by more
  than 3 SE for ℓ = 3 (predicted gap 86 SE) and ℓ = 11 (3.9 SE).
* **P205 (control, no cubic law):** for ℓ = 11 and 17, among p with 3 | n the
  cube rate of z in each class of p mod 3ℓ lies in [0.25, 0.42].

Kill: any of P203–P205 failing.

## Outcome (recorded after the run)

* **P203 held:** +0.18, +0.70, +0.61, −0.13, +0.56 SE.
* **P204 held:** the unentangled model is off by +86.2 SE (ℓ = 3) and
  +4.6 SE (ℓ = 11).
* **P205 held:** cube rates lie in [0.325, 0.342] for every class of p mod 3ℓ
  (the registered ℓ = 11, 17, and also ℓ = 19, 41).
