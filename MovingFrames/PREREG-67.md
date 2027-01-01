# Pre-registration · phase 67: the prime upper bound for p ≡ 1 mod 4

Written 2027-01-01 at f9b47d95e, before the proof.

§65 proved r(p) | (p+1)/4 for primes p ≡ 3 mod 4 and left p ≡ 1 mod 4 as
measured only (r(p) | (p−1)/4 for all 1124 such primes below 20000).

* **P114:** for every prime p ≡ 1 mod 4 with p ≠ 5, the labels of
  (2+i)^m and (2−i)^m mod p agree at m = (p−1)/4; so, with §66,
  r(p) | (p−1)/4.

Route, avoiding ℤ[i]/p ≅ F_p × F_p: write p = a² + b² (Mathlib) and
π = a + bi, prime since its norm is prime. In ℤ[i]/π, a domain of
characteristic p, Frobenius fixes every element (i^p = i), so nonzero x
has x^(p−1) = 1. Then s = (2−i)^m (2+i)^(m(p−2)) has s⁴ = 1, so s is a
unit u of ℤ[i] mod π, i.e. π | (2+i)^m u − (2−i)^m =: D. Conjugation and
u ū = 1 give π̄ | D. π and π̄ are not associate (p is odd and not a
square), so p = π π̄ | D.

Kill: the proof needs an extra hypothesis beyond p ≡ 1 mod 4, p ≠ 5.
The data for this were measured in §65 (prime_control.py), so no new
control is needed; §65's control already covers this claim.

## Outcome (recorded after the run)

* **P114 held:** `prime_collision_one`, `order_dvd_prime_one`, with no
  hypothesis beyond p ≡ 1 mod 4 and p ≠ 5. Standard axioms only. Kill not
  triggered.
* The route was as registered: `prime_of_norm_prime`, `frob_fix`,
  `cong_mod_pi`, then conjugation and non-associateness of π and π̄.
* Failed compiles: two. A bound step that needed a cast and no
  `interval_cases`, together with a Nat arithmetic rewrite; then a
  malformed final rewrite.
