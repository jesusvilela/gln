# Pre-registration · phase 99: the unit order ρ(p)/r(p) (question, then prediction)

Written 2027-01-02 at c60381cb0. ρ(p) is the order of z = g/ḡ in
(ℤ[i]/p)^×, which is the Lucas rank of apparition (§84). r(p) is its
order modulo units, so ρ/r ∈ {1, 2, 4}.

* **Q2 (question, no prediction):** for ℓ = 5 and p < 10⁶, tabulate ρ/r
  by (p mod 16, p mod 5) and report whether any class is deterministic.
* **P167 (committed now, tested on [10⁶, 5·10⁶)):** whatever class rule Q2
  suggests holds there without exceptions. If Q2 shows no deterministic
  class, P167 is vacuous and is reported as such.

Kill: P167 exceptions on the held-out range.

## Outcome (recorded after the run)

* **Q2:** 28 of 32 classes deterministic below 10⁶ (table in README
  §99).
* **P167 held:** 0 exceptions in 236,316 primes in [10⁶, 5·10⁶).
* The four mixed classes matched their Q2 proportions on the held-out
  range (≈ 1/6 : 1/6 : 2/3, and 1/2 : 1/2).
