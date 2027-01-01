# Pre-registration · phase 71: the step law at prime powers

Written 2027-01-01 at 0c0c21982, before the proof. RAY_DEPTH.md records
that only r(p) | r(p^(k+1)) | p^k r(p) is proved, not the step law.

* **P122:** for a prime p ≠ 5 and k ≥ 1,
  r(p^k) | r(p^(k+1)) | p·r(p^k).
  Route: if p^k | x − y with k ≥ 1, then p | x − y, so p divides the
  geometric sum Σ x^i y^(p−1−i) (Mathlib `dvd_geom_sum₂_self`), and
  p^(k+1) | (x − y)·Σ = x^p − y^p.
* **P123 (measured):** at each step the factor is p except r(463²) =
  r(463). `step_control.py` checks, for odd primes p < 200, p ≠ 5, and
  p^(k+1) < 10⁷, that r(p^(k+1)) = p·r(p^k) with the single exception
  (463 is above 200, so the control expects no exception). Kill: any
  other ratio.

## Outcome (recorded after the run)

* **P122 held:** `order_step`, via `lift_step` and `collides_step`.
  Compiled on the first attempt, standard axioms only.
* **P123 measured:** factor p at all 123 steps. Kill not triggered.
* Caveat: above 20000 the control uses the step law itself to restrict
  r(p^(k+1)) to {r, p·r}; only its plain-iteration part below 20000 is
  independent. The control ran before this file was committed, after the
  predictions were written.
