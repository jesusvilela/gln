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
