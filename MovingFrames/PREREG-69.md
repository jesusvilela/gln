# Pre-registration · phase 69: prime powers, and the exceptional prime 463

Written 2027-01-01 at d5a1e52ff, before the proof. §68 reduced r to prime
powers up to a factor 4.

* **P117 (to prove):** for a prime p ≠ 5 and k ≥ 0,
  r(p) | r(p^(k+1)) | p^k r(p). Route: Mathlib's `dvd_sub_pow_of_dvd_sub`
  lifts p | x − y to p^(k+1) | x^(p^k) − y^(p^k).
* **P118 (to certify in Lean by kernel computation):** r(463) = 116 and
  r(463²) = 116. So the right-hand divisibility is not always equality.
* **P119 (measured only):** 463 is the only odd prime p ≤ 3·10⁶, p ≠ 5,
  with r(p²) = r(p). For all others r(p²) = p r(p).

Exploratory (not blind): the pattern and the exception were found by
search before this file. 463 was confirmed by plain iteration
(r(463) = r(463²) = 116, r(463³) = 53708 = 463·116). Equivalent form:
463² | U₄₆₄ for the Lucas sequence U(4, 5) (roots 2 ± i), a
Wall–Sun–Sun-type condition; not a Wieferich prime to base 5 or 2+i.

Literature: a web search found the k-Wall–Sun–Sun framework (Q = −1) but
nothing on U(4, 5) or on 463. I claim no novelty: such searches over
(P, Q) may exist.

Control: `power_control.py` reruns the search to 10⁶ with an
independent check by plain iteration for p < 2000. Kill: P118's kernel
check fails, or a second exception below 10⁶ appears.

## Outcome (recorded after the run)

* **P117 held:** `order_prime_pow`. **P118 held:** `exceptional_463`,
  by `decide +kernel`, standard axioms only.
* **P119 measured:** `power_control.py` finds 463 as the only exception
  among 78496 odd primes up to 10⁶, p ≠ 5. Plain iteration agrees for
  p < 2000. Kill not triggered.
* The control ran in the same command as this file's commit, just
  before it; the predictions were already written.
* Exploratory extension (after the outcome above, not pre-registered):
  `wss_search.c` tested all 189,961,810 odd primes below 4·10⁹, p ≠ 5,
  and found only 463. The test is exact given P117 and §65/§67; only the
  C code is unverified, and it agrees with the Python search below 10⁷.
* Failed compiles: three. First a missing import, side goals from
  rewriting without naming the coprimality proof, and an over-eager case
  split; then two rounds of exponent rewrites in the lifting lemma.
