# Pre-registration · phase 82: held-out split primes (measured)

Written 2027-01-01 at 26df022dd, before any search for these ℓ.
§80 found 9 exceptional primes for ℓ ∈ {13, 17, 29, 37, 41}, against 12.5
expected. This cycle tests the same 1/p heuristic on split primes that
were not looked at.

* **P142:** for ℓ ∈ {53, 61, 73, 89, 97, 101}, the total number of primes
  p < 10⁷ (p ∤ 2ℓ) with r_ℓ(p²) = r_ℓ(p) lies in the central 99% Poisson
  interval for λ = Σ_ℓ Σ 1/p ≈ 15.
* **P143:** pooled with §80 (eleven ℓ), the total lies in its own 99%
  interval.

Test: the §81 criterion (proved), with the direct check below 3000.
Kill: either count outside its interval.
Code: `wss_split.py N l1,l2,…`, run unchanged except for the list of ℓ.

## Outcome (recorded after the run)

* **P142 held:** 15 against λ = 15.17, interval [6, 26].
* **P143 held:** pooled 24 against λ = 27.66, interval [15, 42].
* Deviation: the script gained an ℓ-list argument and a neutral final
  message; the test itself is unchanged.
