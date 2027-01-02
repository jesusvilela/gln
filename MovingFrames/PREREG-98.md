# Pre-registration · phase 98: the Wieferich quotient at inert primes (measured)

Written 2027-01-02 at 161af7ce5, before computing inert quotients.
At an inert p (p ≡ 3 mod 4), D = (g^B·u − ḡ^B)/p mod p satisfies
D = −u·D̄, so it lies on a line over F_p. The coordinate c is D.im if
u = 1, and D.re if u ∈ {−1, i, −i}. The relation will be asserted for
every p.

* **P165:** for ℓ = 5 and ℓ = 13, the inert primes p < 2·10⁶: c/p is
  uniform in 20 bins, with χ² p-value > 0.001.
* **P166 (consistency):** c = 0 exactly at the known inert exceptional
  primes below 2·10⁶: 463 for ℓ = 5, and none for ℓ = 13 (73 is split).

Kill: χ² p < 0.001, or P166 failing.

## Outcome (recorded after the run)

* **P165 held:** χ² p ≈ 0.90 (ℓ = 5) and 0.68 (ℓ = 13). The line relation
  held at every p.
* **P166 held:** zeros [463] for ℓ = 5, none for ℓ = 13.
