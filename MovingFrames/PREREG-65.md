# Pre-registration · phase 65: an upper bound on the ray depth at primes

Written 2027-01-01 at 96e238bf3, before the proof.

§21–§64 bound the collision depth r(M) from below (logarithmically) and
say exactly when that bound is attained. Nothing bounds r from above.

* **P110 (to prove):** for every prime p ≡ 3 mod 4, the ray labels of
  (2+i)^m and (2−i)^m mod p agree at m = (p+1)/4. So r(p) ≤ (p+1)/4.
  Route: in ℤ[i]/p, a domain, Frobenius gives (2+i)^p = 2−i, so
  t = (2+i)^((p−1)m) satisfies t⁴ = (2+i)^(p²−1) = 1, and the only
  fourth roots of 1 in a domain containing i are ±1, ±i.
* **P111 (measured only):** for primes p ≡ 1 mod 4, p ≠ 5, r(p) divides
  (p−1)/4. This needs ℤ[i]/p ≅ F_p × F_p and is not attempted here.

Exploratory check already run (not blind): r(p) | (p ∓ 1)/4 held for all
548 primes 3 ≤ p < 4000, p ≠ 5; for p ≡ ±1 mod 8 it sometimes also divides
(p ∓ 1)/8, for p ≡ ±3 mod 8 it never did.

Control: `prime_control.py` recomputes r(p) by the iteration of
ray_control.py (not by the Phase 64 criterion) for primes up to 20000 and
checks the divisibility. Kill: a prime where it fails.

Scope and novelty: this is a rank-of-apparition statement of classical
Lucas-sequence type; I expect it is known and claim no novelty. It gives
a lower bound ~ log₅ p and an upper bound (p+1)/4, and the data show the
truth is usually near the upper end.

## Outcome (recorded after the run)

* **P110 held:** `prime_collision`, with `prime_divides` as the §64 form.
  Standard axioms only.
* **P111 measured only:** r(p) | (p−1)/4 for all 1124 primes p ≡ 1 mod 4
  below 20000, p ≠ 5. Control `prime_control.py` also confirms
  r(p) | (p+1)/4 for all 1136 primes p ≡ 3 mod 4 there. Kill not
  triggered.
* Deviation: the proof gives r(p) ≤ (p+1)/4, not divisibility. The two
  are equivalent once collision depths are shown to be the multiples of
  r(p), which was not formalized.
* Failed compiles: two. First an unimported Mathlib file and a cast;
  then `simp` making no progress on numerals, a `simpa` that reduced the
  Fermat fact to True, and a wrong cancellation lemma.
