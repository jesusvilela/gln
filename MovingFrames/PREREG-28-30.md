# Pre-registration · phases 28–30

Written 2027-01-01 at a5ee85263, before any proof or computation of this
cycle. The user chose "very even SO(2n)".

## Question

Phase 26 proves the SO(4) case. For SO(2n), which nilpotent classes does
the standard representation fail to separate, and does the middle exterior
power Λⁿ₊ repair it?

## What Mathlib supports

Mathlib at d13f23b7 has no Cauchy–Binet theorem, no generalized Laplace
expansion, no Pfaffian and no Hodge star on exterior powers. A Lean proof
of the Λⁿ₊ separation for all n would need that theory first. It is not
attempted in this cycle. The cycle separates what can be proved for all n
from what is measured at 2n = 8.

## Predictions

**P28 · the standard representation is blind, for every n (Lean).** On
R^(n ⊕ n) with the split form G pairing the two copies, the swap P of one
coordinate pair lies in O(G) with det P = −1. For every N in so(G),
P N P is in so(G) and has the same layers as N at every depth. The same
holds for any X in O(G).

**P29 · where the blindness can bite (Lean).** If every part of a partition
of m is even and occurs with even multiplicity, then 4 divides m. So very
even classes exist only in SO(4k). Script check: very even partitions of
4k are counted by p(k), for k ≤ 6.

**P30 · exact census at 2n = 8, over 𝔽₁₀₁.** For every orthogonal partition
of 8, build a standard nilpotent N on an orthogonal sum of Jordan blocks.
* If λ has an odd part, the map −1 on one odd block and 1 elsewhere lies in
  the O-stabilizer of N with determinant −1. So the O-orbit is a single
  SO-orbit. Predicted for every non-very-even λ.
* If λ is very even, exactly [4,4] and [2,2,2,2], the form is split. The
  Λ⁴₊ test of Phase 26 takes different values on N and P N P.
* Measured, not proved: on Λ⁴ (dimension 70), S² = 1, and
  C(X) S = det X · S C(X) for 200 random orthogonal X, built as products
  of reflections. A single failure kills the use of the test at 2n = 8.
* Regression: at 2n = 4 the census reproduces Phase 26. At 2n = 6 there
  is no very even partition.

## Kill and fallback conditions

* If some non-very-even λ has no determinant −1 stabilizer element of the
  block form, the prediction for that λ fails and is reported.
* If the test fails to separate a very even pair, P30 fails for that λ.
* Out of scope: a Lean proof for general n of the Λⁿ₊ separation, half-spin
  representations, rational splitting over non-closed fields, exceptional
  groups, global functoriality.

## Outcome of P30 (recorded after the run, before P31)

* Held: all 10 orthogonal partitions of 8 and all 5 of 6 have a
  determinant −1 stabilizer element, so their O-orbits are single
  SO-orbits. The very even ones are exactly [4,4] and [2,2,2,2]. S² = 1,
  and C(X) S = det X · S C(X) held for 200 random orthogonal X at 2n = 8
  and 100 at 2n = 4. The count p(k) held for k ≤ 6.
* **Failed:** the pre-registered test "C(1+N) fixes every vector of Λ⁴₊"
  is false for both N and P N P, for [4,4] and for [2,2,2,2]. It does not
  separate at 2n = 8. At 2n = 4 it reproduces Phase 26.
* Observed, not predicted: the rank of (C(1+N) − 1)(1 + S) differs,
  25 against 29 for [4,4] and 14 against 20 for [2,2,2,2]. It was found
  after the fact, so it is not evidence yet. It is tested below as P31.

## Amendment · P31, written before its run

Rank is preserved by conjugation with an invertible matrix commuting with
S. So if C(X) S = S C(X) for X in SO, the rank r₊(N) of
(C(1+N) − 1)(1 + S) is an SO-invariant. Prediction, over 𝔽₁₀₉, fresh seed,
2n = 8:
* for each very even λ and 100 random X in SO(B), r₊(X N X⁻¹) = r₊(N);
* for 100 random X in O(B) with det X = −1, r₊(X N X⁻¹) = r₊(P N P);
* the two values differ, reproducing 25/29 and 14/20;
* as a control, for every non-very-even λ, r₊ takes one value on both
  components.
A single mismatch kills P31.

## Outcome of P31 (recorded after its run)

* Held. Over 𝔽₁₀₉ with a fresh seed: r₊ = 25 on 100 SO-conjugates of the
  [4,4] nilpotent and 29 on 100 determinant −1 conjugates; 14 and 20 for
  [2,2,2,2]. Every one of the 8 non-very-even classes takes a single value
  on both components (10 + 10 samples each).
* Status: measured, not proved. The invariance rests on the sampled
  identity C(X) S = det X · S C(X) at 2n = 8. The Lean proof of that
  identity exists only for 2n = 4 (Phase 26).
