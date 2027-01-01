# Pre-registration · phases 19–21

Written 2027-01-01 before any proof or computation of this cycle.
Baseline: `lake env bash MovingFrames/check.sh` at 47e9ac2aa exits 0 with
Lean 4.34.1 and Mathlib d13f23b7; every audited result uses only
propext, Classical.choice and Quot.sound.

## Question

Phase 18 leaves this open. Ideal-class characters separate a target vᵏ
from its competitors only below the order of one class ratio. In a
class-number-one field that order is 1. Which unit-valued finite-order
families can push the separation depth past any given bound B?

## Predictions

**P19 · general split fibre.** Give each place u a label c(u) in a
commutative group and fix a target v. Call a nonzero exponent vector b
that vanishes at v a *zero-sum word of length* |b| when
∏ (c(u)/c(v))^{b(u)} = 1. Prediction: every competitor of norm pᵏ is
separated from vᵏ **iff** no zero-sum word has length 1 … k. The first
collision depth r is the least zero-sum length, and r ≤ ord(c(u)/c(v))
for every u ≠ v. With exactly two places r is the Phase 18 order.

**P20 · refinement.** If c = π ∘ c′ for a group homomorphism π, then
every depth separated by c is separated by c′. Finer label groups never
lose depth.

**P21 · Gaussian integers at 5.** Take v = (2+i), w = (2−i) and an
integer M coprime to 5. Label x coprime to M by its class in
(ℤ[i]/M)ˣ modulo the image of the units {±1, ±i}. Prediction: if
M² > 4·5ᴮ then these labels separate (2+i)ᵏ from every
(2+i)^{k−s}(2−i)^s with 1 ≤ s ≤ k ≤ B. Reason: a collision forces M to
divide a nonzero element of norm at most 4·5ˢ.

Numerical prediction for the exact control: for every M ≤ 400 coprime
to 5, the computed collision depth r(M) satisfies
5^{r(M)} ≥ M²/4 (equivalently the theorem's bound never fails). Any
violation is a bug in the proof or the code. Exploratory, not predicted:
how far r(M) exceeds this bound.

## Kill and fallback conditions

* P19 is killed by any counterexample from a brute-force search over
  small cyclic and product groups. The search runs before the Lean proof.
* If finiteness of the quotient ring or the unit quotient cannot be
  obtained from Mathlib, P21 is reduced to the element-level divisibility
  theorem. The translation to a finite group is then marked DERIVED by hand.
* Wiring P21 into the ideal-indexed `finite_factor` of Phase 18 needs a
  `Fibre` instance for ℤ[i] and well-defined labels on ideals. It is not in
  scope for this cycle. If attempted it is a separate amendment.
* No result here constructs continuous idele-class characters or derives
  any twisted analytic comparison from the untwisted one.

## Outcome (recorded after the runs)

* P19 held. Brute force came first: no counterexample in 1,996
  labellings. Lean then proved `separated_iff`, `separated_iff_lt`,
  `depth_le_order` and `two_places` in Phase19.lean. The ideal form is in
  Phase20.lean.
* P20 held. It is `word_map` and `refinement` in Phase19.lean.
* P21 held without using the fallback. Lean proves finiteness of both
  quotients, `no_word`, `ray_depth` and `ray_character`. The numerical
  prediction held for all 319 moduli prime to 5 in [2, 400].
* Not done, as declared: wiring into the ideal-indexed `finite_factor`,
  idele-class continuity, and any twisted analytic comparison.
* Amendment: the phases map to the predictions as 19 ↔ P19 and P20
  (abstract), 20 ↔ P19 on ideals, 21 ↔ P21. This split was decided
  during writing and does not change any prediction.
