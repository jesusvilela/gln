# Pre-registration · phase 79: the depth bound for every split prime ℓ

Written 2027-01-01 at d1e561d7b, before the proof. §77 asserted, but did
not prove, r_ℓ(p) | (p ∓ 1)/4 for ℓ ≠ 5.

* **P138:** for primes p, ℓ with ℓ ≡ 1 mod 4, p ≠ ℓ, p odd, and any g with
  g·ḡ = ℓ, there is a unit u with p | g^B·u − ḡ^B, where
  B = (p+1)/4 if p ≡ 3 mod 4 and B = (p−1)/4 if p ≡ 1 mod 4.
  Route: a helper, `fourth_reach`, says b⁴ = a⁴ in a domain gives
  b = a·u for a unit u. For p ≡ 3, x^(p+1) = x·x^p = xy and
  y^(p+1) = y·y^p = yx (Frobenius). For p ≡ 1, X^(p−1) = 1 = Y^(p−1)
  mod π, then `lift_pi_gen`.

Kill: extra hypotheses needed.

## Outcome (recorded after the run)

* **P138 held, with fewer hypotheses than stated:** `gen_bound_three`
  needs no condition on g. `gen_bound_one` needs g·ḡ = ℓ prime and
  ℓ ≠ p. ℓ ≡ 1 mod 4 was not needed: ℓ = 2 (g = 1 + i) is covered too. Compiled on the first attempt, standard axioms only.
