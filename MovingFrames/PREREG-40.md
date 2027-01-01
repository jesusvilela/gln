# Pre-registration · phase 40: dim L(N) ≤ n

Written 2027-01-01 at 3fa74d15a, before the proof, under the open goal.

* **P55:** over a field K, with V finite-dimensional, B nondegenerate and
  N skew for B, 2 · dim L(N) ≤ dim V. Route: Phase 39 gives
  L ≤ L^⊥, and Mathlib's `finrank_add_finrank_orthogonal'` gives
  dim W + dim W^⊥ = dim V + dim(W ⊓ ker B). No reflexivity assumption.

So the measured equality dim L(N) = n for very even N reduces to the
lower bound dim L(N) ≥ n, which is where Jordan chains enter.

Kill: if the Mathlib lemma needs reflexivity after all, add `B.IsRefl`
and record it.

## Outcome (recorded after the run)

* **P55 held:** `canon_half`, with no reflexivity needed. Nondegeneracy
  enters through `Nondegenerate.ker_eq_bot`.
* One failed compile: the iff lemma name guessed first does not exist.
* So dim L(N) = n for very even N reduces to the lower bound
  dim L(N) ≥ n, which is still measured.
