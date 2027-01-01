# Pre-registration · phase 56: testing the arithmetic hypotheses

Written 2027-01-01 at 335f2777a, before the proof.

`rayChar_count` (§53) assumes `LocalData` and twisted `SameTail`
comparisons. Two questions a reviewer should ask have no Lean answer yet.

* **P93 (not vacuous):** for every list s of chain lengths there is
  L : LocalData 0 (profile s) at 2+i such that, for every depth m and every
  ray character χ mod M ≠ 0, the χ-twisted series of L satisfies SameTail
  with itself. In particular its abscissa is finite.
* **P94 (the twists are needed):** for every s and t there are
  L₁ : LocalData 0 (profile s) and L₂ : LocalData 0 (profile t) whose
  *untwisted* series satisfy SameTail at every depth. So the untwisted
  comparison alone never determines the chain counts. Route: L₂ is L₁ with
  the data at 2+i and 2−i exchanged.

Control: enumerate ideals of norm 5ᵏ, k ≤ 6, for random s and t. Predicted:
untwisted sums agree always; when the profiles differ at a depth, some
character mod 11 separates the sums at some k ≤ 2.

Scope: these weights are built by hand, not from automorphic data. P93
shows consistency, not that interesting instances exist.
Kill: an untwisted disagreement.

## Outcome (recorded after the run)

* **P93 held:** `hypotheses_satisfiable`. **P94 held:**
  `untwisted_insufficient`. Standard axioms only.
* Control `swap_control.py`, seed 565656: untwisted sums agree for all 200
  pairs, depths 0 to 4, k ≤ 6. All 170 cases with different profiles of
  size at most 2 are separated by a character mod 11 at some k ≤ 2. The
  size restriction was added when writing the script, before its first
  run; it is the range where k ≤ 2 suffices. Kill not triggered.
* Failed compile: one wrong lemma name.
