# Pre-registration · phase 129: the full index distribution (prediction)

Written 2027-01-02 at 9fb2e9cc1, before any z is computed for this test.
§128 matched the mean; this tests the whole distribution of the index m/r
under the same per-prime model: z uniform given the laws. Each prime gets an
exact distribution over index buckets 1, 2, …, 8, 9+, summed over primes
([ring_index.py](ring_index.py) `model`, expected counts computed first).

g = 3+ω (ℓ = 7) and 1+√−2 (ℓ = 3), 7 ≤ p < 2·10⁷. The two models differ
most there (expected counts below 2·10⁷, conditional vs unconditional:
index 7 at 9,078 vs 18,154 for 3+ω; index 3 at 84,498 vs 126,705 for 1+√−2).

* **P210:** χ² of observed against conditional expected counts, 8 df, has
  p > 0.001 for both g.
* **P211:** against the unconditional model, p < 10⁻⁶ for both g.

Kill: either failing. The same primes were used for the §125 and §128
statistics, which are functions of these counts (index 1 and the mean), so
this is not independent of those tests. It adds the other seven buckets.
