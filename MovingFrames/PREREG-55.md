# Pre-registration · phase 55: the splitting theorem without our definitions

Written 2027-01-01 at 1f452de24, before the proof.

`splits_iff` (§52) is stated with `split`, `Pm` and `IsJordan`, which a
reviewer must check by hand. This cycle removes them.

* **P91:** let 2 ≠ 0, G an invertible symmetric n × n matrix over a field,
  and N nilpotent with NᵀG + GN = 0. Then every X with XᵀGX = G and
  XN = NX has det X = 1, if and only if
  2·dim ker N^(2c+1) = dim ker N^(2c) + dim ker N^(2c+2) for every c.
  This also drops the restriction to the split form and to even n.
* **P92:** `split n` is Mathlib's `LieAlgebra.Orthogonal.JD`, reindexed.

Control, exhaustive over F₃: G = I₃, I₄ and diag(1,1,1,−1), the last not
split. For every nilpotent, search all of O(G). Predicted: the two sides
agree for all, and the left side holds for some nilpotent only when G = I₄.
Kill: one disagreement.

## Outcome (recorded after the run)

* **P91 held:** `centralizer_det_one_iff`. **P92 held:** `split_eq_JD`.
  Standard axioms only; no failed compiles.
* Control `forms_control.py`, exhaustive over 𝔽₃: |O| = 48, 1152, 1440;
  9, 81 and 81 nilpotents. The two sides agree on all of them, and hold
  for 0, 16 and 0. Kill not triggered.
