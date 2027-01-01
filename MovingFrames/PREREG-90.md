# Pre-registration · phase 90: held-out test of the quartic law (measured)

Written 2027-01-01 at 5799e7664. The law was found post hoc in §89 on
p < 2·10⁶. No prime above 2·10⁶ has been examined for it.

* **P154:** for every prime p in [2·10⁶, 2·10⁷) with 4 | B and
  p ≡ ±1 mod 5: r(p) | B/4 iff p ≡ ±1 mod 80. No exceptions.
* **P155:** on primes in [2·10⁶, 6·10⁶), the index model with the
  square-law and fourth-power bits fits every k ≤ 12 within 4 sd.
* **Q1 (question, no prediction):** for ℓ = 13 (g = 2+3i) and
  p < 2·10⁶, with 4 | B and (13/p) = 1: is the fourth-power bit a function
  of (p mod 16, p mod 13)? Either answer will be reported.

Kill: any exception to P154, or any k outside 4 sd in P155.
Code: `quartic_law.py` (new), and `index_dist.py` with a lower bound.

## Outcome (recorded after the run)

* **P154 held:** 0 exceptions in 140,184 primes.
* **P155 held:** max |z| = 2.29 (k = 5).
* **Q1:** yes. For ℓ = 13 the bit is deterministic in all 12 classes
  (p mod 16, p mod 13): a fourth power iff εp mod 13 ∈ {1, 3, 9}. This
  gives the general conjecture in README §90, tested separately (§91).
* Deviation: `index_dist.py` gained a lower-bound argument.
