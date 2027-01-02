# Pre-registration · phase 107: how often the depth is maximal (prediction)

Written 2027-01-02 at 0e6010570, before the run. This is an Artin-type
question; the two-variable Artin problem for orders of a/b mod p
(Moree–Stevenhagen) is classical, so no novelty is claimed. Here inert
primes are included and z lives in the norm-one group.

From `coll_least` (§106), r = ρ/gcd(ρ, 4) and v₂(ρ) = v₂(4B) − s:
* If B is odd, the 2-part of r is always full.
* If B is even, it is full iff s = 0, i.e. (ℓ/p) = −1.
* For an odd prime q | B, the q-part is lost iff z is a q-th power in G
  (heuristic probability 1/q).

Prediction, with A₃ = ∏_{q ≥ 3}(1 − 1/(q(q−1))) = 0.747912:

* **P177:** the density of primes with r(p) = B is
  ¾ · A₃ = 0.560934. For ℓ = 5 on p < 10⁷, and for the other eleven ℓ
  pooled on p < 10⁶, the observed proportion lies within 4 standard
  errors. The pre-registered caveat: a miss would point to entanglement
  (for example at q = 3 or q = ℓ), not refute the §106 theorem.
* **P178 (exact):** r(p) < B for every p with B even and (ℓ/p) = 1.
  There are no exceptions; this follows from §106 plus the square law.

Kill: P177 outside 4 SE for either sample, or any P178 exception.

## Outcome (recorded immediately after the runs, before any diagnosis)

* **P177 killed for ℓ = 5:** 379,507 of 664,577 primes below 10⁷ had
  r = B, a proportion of 0.57105 against 0.56093 predicted, **+16.6 SE**.
  The eleven other ℓ pooled (863,456 primes below 10⁶) gave 0.56183,
  +1.67 SE, inside the bound.
* **P178 held:** 0 exceptions in both samples.

## Post-publication correction (§118)

§75/§77 had already derived the density constant C_ℓ, so P177 was designed in ignorance of the repository.
