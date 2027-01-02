# Pre-registration · phase 72: after one factor p, every step is p

Written 2027-01-01 at 379aa9c34, before the proof. §71 proved each step
p^k → p^(k+1) multiplies r by 1 or p. Measured (exact given §71): among
9590 odd primes ≤ 10⁵, p ≠ 5, up to p⁵, the only factor-1 step is
463 → 463².

* **P124:** for an odd prime p ≠ 5 and k ≥ 1, if r(p^(k+1)) = p·r(p^k)
  then r(p^(k+2)) = p·r(p^(k+1)).
  Route, not using primality of p in ℤ[i] (false for p ≡ 1 mod 4):
  (A) if p^k | x − y, p^(k+1) ∤ x − y and y is invertible mod p up to a
  unit factor 5^n, then p^(k+2) ∤ x^p − y^p (Mathlib's
  `odd_sq_dvd_geom_sum₂_sub`, then coprimality with 5); (B) two units of
  ℤ[i] congruent mod an odd p are equal.
* **P125:** consequences. If r(p²) = p·r(p), then
  r(p^(k+1)) = p^k·r(p) for all k. And r(463^(k+2)) = 463^k·116 for all
  k, with the base r(463³) = 463·116 certified by kernel computation.

Kill: P124 needs more hypotheses, or the kernel check at 463³ fails.
No new control: `step_control.py` and the exploratory run above are the
measured side.

## Outcome (recorded after the run)

* **P124 held:** `step_exact`, via the pre-registered route
  (`not_dvd_lift`, `units_eq_of_dvd`). No hypotheses beyond the
  pre-registered ones: p odd and p ≠ 5.
* **P125 held:** `all_steps`, `steps_after`, `depth_463`. The kernel
  checks are at j = 116 modulo 463, 463² and 463³. For 463³ it checks
  non-collision and then uses the step law, not the depth-53708 power.
* Failed compiles: five. The unit bounds needed r² + i² = 1 restated for
  nlinarith. A `change` at a shifted index failed; an intermediate draft
  also had `sorry` placeholders, all removed. Then a coercion of `u ^ p`,
  and a missing coprimality argument plus a missing NormNum.Prime import.
  The final file has no `sorry` and uses standard axioms only.
