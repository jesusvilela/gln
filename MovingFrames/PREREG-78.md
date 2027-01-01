# Pre-registration · phase 78: the square law for every split prime ℓ

Written 2027-01-01 at 4cbd96aad, before the proof. §77 measured the law
for ℓ = 13, 17, 29, 37.

* **P136:** for primes p, ℓ with p ≡ 7 mod 8, ℓ ≡ 1 mod 4 and p ≠ ℓ, and
  any g ∈ ℤ[i] with g·ḡ = ℓ: there is a unit u with
  p | g^j·u − ḡ^j at j = (p+1)/8 iff ℓ is a square mod p
  (equivalently p is a square mod ℓ).
  Route: §74's proof with 2+i → g. Frobenius on a general element uses
  Fermat for its integer coordinates. Nonzero cancellation replaces the
  unit lemmas specific to 5.
* **P137 (stretch):** the same for p ≡ 1 mod 8 at j = (p−1)/8, modulo π
  as in §74. May be deferred; that is a non-result, not a kill.

Kill: P136 needs hypotheses beyond those listed.

## Outcome (recorded after the run)

* **P136 held:** `gen_square_law_seven`, with exactly the listed
  hypotheses. Standard axioms only. Failed compiles: one (a rewrite that
  hit both g and ḡ, and an `euler_criterion` argument).
* **P137 deferred:** not attempted. It needs Phase 74's `lift_pi`
  (specific to 2 ± i) redone for general g. A non-result, as
  pre-registered.

## Amendment (after the commit that recorded P137 as deferred)

* **P137 held after all:** `gen_square_law_one`, via `lift_pi_gen` and
  `conj_rel`. It compiled on the first attempt, standard axioms only.
  It was attempted in the next cycle, after the deferral had been
  committed (3e9b5d998).
