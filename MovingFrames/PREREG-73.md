# Pre-registration · phase 73: how often r(p) attains its bound (measured)

Written 2027-01-01 at f53e1ad00, before running the count below. Earlier
data: r(p) = (p ∓ 1)/4 for 1304 of the 2260 primes below 20000 other than
2 and 5 (prime_control.py). No formula for which primes attain it.

Model. Modulo p the depth r(p) is the order of z = label(2+i)/label(2−i)
in a group of order dividing B = (p ∓ 1)/4 (proved, §66–67). If z behaved
like a uniformly random element of a cyclic group of order B, the chance
of order exactly B would be φ(B)/B. This is the naive Artin heuristic;
known Artin-type problems often need entanglement corrections to it.

* **P126 (measured):** over primes 5 < p < 2·10⁵ (and p = 3), the count
  with r(p) = B is within 2% (relative) of E = Σ φ(B)/B. The sampling
  s.d. is about 0.5·√N ≈ 0.7% of E, so 2% is about 3 s.d.
* **P127 (measured):** the same holds separately for p ≡ 1 and p ≡ 3
  mod 4.

Kill: a relative gap above 2% in the total or in either class. That would
mean z is not random-like: some entanglement, such as z being forced to be
a square for some p, and it would be the finding to explain.
Control: `bound_density.py`. r(p) = B is tested by checking for each prime
q | B that there is no collision at depth B/q. It is independent of
prime_control.py (which scans divisors). Its results agree with that
script below 20000 (checked in the script).
No Lean this phase.

## Outcome (recorded after the run)

* **P126: passed narrowly.** The total gap is +1.93%, under the 2% line.
* **P127: failed for p ≡ 1 mod 4 (+2.15%)**, passed for p ≡ 3 mod 4
  (+1.70%). The kill condition was triggered.
* All gaps are positive and persist at larger ranges (+1.74% over 348,511
  primes below 5·10⁶, about 12 s.d.), so the random model is wrong. The
  pre-registered passes were luck of the threshold.
* **Exploratory, after the run:** the per-prime q marginals and pairwise
  correlations isolated the pair (2, 5), at 42 s.d. The mod-40 table then
  showed the square law: when 2 | B, r(p) | B/2 exactly when p ≡ ±1 mod 5.
  It holds without exception below 5·10⁶, and the corrected model fits
  (|z| ≤ 0.7). None of this was pre-registered. The square law has an
  informal proof (README §73) but no Lean proof; that is a candidate
  next phase.
