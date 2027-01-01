# Pre-registration · phase 76: the exact factor for coprime moduli

Written 2027-01-01 at 81ff141fb, before the proof and the control.
Phase 68 proved lcm | r(MN) | 4·lcm; the ratio was measured as 1, 2 or 4
(1819 : 876 : 966) with no rule.

* **P132:** for M, N ≥ 3, coprime to 5 and to each other, let
  L = lcm(r(M), r(N)), and let u_M and u_N be units with
  M | (2+i)^L·u_M − (2−i)^L and N | (2+i)^L·u_N − (2−i)^L. Then
  r(MN) = L · ord(u_M·u_N⁻¹), where the order is taken in {±1, ±i}.
  Route: mod M the unit is unique (units are distinct mod M ≥ 3), and
  (2+i) is invertible mod M. So a collision mod MN at depth L·k forces
  u = u_M^k = u_N^k. Conversely, equal powers give a common unit, and
  coprimality glues the two congruences.
* **P133 (measured):** `factor_control.py` recomputes r(MN) by plain
  iteration for all coprime pairs 3 ≤ M < N with MN < 3000, both prime
  to 5, and checks the formula with u_M, u_N found by search. Kill: any
  mismatch.

## Outcome (recorded after the run)

* **P132 held:** `order_mul_exact`, by the pre-registered route.
  Helpers: `units_eq_of_dvd_int`, `cancel_v0`, `unit_power`. Standard
  axioms only.
* **P133 held:** the formula is exact on all 3062 pairs (factors
  1418 : 678 : 966). The control ran before the Lean proof.
* Failed compiles: two. An `IsCoprime.map` cast, and a rewrite through an
  unfolded `set` variable.
