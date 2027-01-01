# Reading guide

Fifty-four short cycles are hard to review in order. This page says what
the programme proves, which files carry it, and where to be sceptical.
The [README](README.md) is the full chronological record.

## The results

K is a field. All are checked by Lean with only propext, Classical.choice
and Quot.sound.

| Result | Statement | Lean |
|---|---|---|
| Nilpotents up to GL | N, N′ nilpotent on a finite-dimensional space are conjugate iff dim ker Nᵐ = dim ker N′ᵐ for all m | [`nilpotent_classification`](Phase50.lean) |
| Jordan bases | every nilpotent has one | [`exists_jordan`](Phase49.lean) |
| Nilpotents up to O(G), Sp(G) | the same criterion, for K algebraically closed with 2 ≠ 0 | [`isometry_classification`](Phase51.lean), [`symplectic_classification`](Phase54.lean) |
| Splitting under SO(2n) | for the split form and 2 ≠ 0, N is not SO-conjugate to its reflection iff all its Jordan chains have even length | [`splits_iff`](Phase52.lean) |
| Star operator | C_n(X) S = det X · S C_n(X) for isometries X of a form G with G² = 1, over any commutative ring | [`star_commute`](Phase33.lean) |
| Recovery at 2+i | *if* the twisted tails agree for every ray character mod M, for local data of bounded degree, the chain counts at 2+i agree | [`rayChar_count`](Phase53.lean) |

The last row is conditional. Its hypotheses, `LocalData` and the `SameTail`
comparisons, are inputs that nothing here derives. It is not progress on
global Langlands for GLₙ, and it does not touch `Challenge.lean`.

## Shortest path through the code

* **Linear algebra:** 48, 49, 50 (Jordan bases, then classification), then
  51 (`isometry_of_conj`) and 52 (`splits_iff`). Phase 54 is a variant of 51.
* **Lagrangian L(N), used by 52:** 39 and 40.
* **Arithmetic:** 18 to 24, then 53, which replaces the label convention
  of 23. These build on the recovery machinery of 07 to 17.

## Superseded as results

Phases 26, 35, 36, 43 to 47 and `very_even_splits` in 51 prove splittings
of particular nilpotents or classes, or build the witnesses for them. `splits_iff` covers the splittings
over fields. They remain because later files import some of their lemmas,
because several hold over commutative rings, and as a record of the route.
Phase 38 is a measurement whose Lagrangian claim 52 later proves (the
family parity is used nowhere).

## Where to be sceptical

* **Statements, not proofs.** Lean checks the proofs. Whether `split`,
  `IsJordan`, `LocalData` and `SameTail` mean what they should is a human
  check. Start there.
* **Controls are not proofs.** Most use a method independent of the Lean
  argument. `jordan_control.py` does not: it runs the same construction.
* **Novelty.** The classification and splitting theorems are classical.
  What is new here is at most the formalization. No systematic search of
  other Lean developments was made.
* **Authorship.** Proofs, controls and text were written by an AI
  assistant working in pre-registered cycles. One external review was
  received, at a5ee852, before Phase 32. Nothing later has been reviewed.

## Checking it

`lake env bash MovingFrames/check.sh` from the repository root compiles
every phase with warnings as errors, prints the axioms and runs the
controls. CI runs the same script.
