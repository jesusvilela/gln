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
