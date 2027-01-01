# Pre-registration · phase 45: gluing witnesses in split coordinates

Written 2027-01-01 at 155396b2f, before the proof, under the open goal.

Let τ : Fin((a+b)+(a+b)) ≃ Fin(a+a) ⊕ Fin(b+b) send low to low and high
to high, and let glue N₁ N₂ be the reindexed block-diagonal matrix.

## Predictions (Lean, over a field)

* **P66:** the conjugate of N₁ ⊕ N₂ by the vector equivalence e induced
  by τ is toLin'(glue N₁ N₂).
* **P67:** if L(N₁) = low₁ and L(N₂) = low₂, then L(glue N₁ N₂) = low. By
  `canon_conj`, `canon_prod`, and a coordinate description of low.
* **P68:** glue (split a) (split b) = split (a+b), so glue preserves
  so(split).

Consequence: with `not_SO_of_canon`, any glue of the §35/§36/§44
witnesses splits under SO. That covers every very even class whose parts
lie in {2, 4}, for the glued representatives. Parts ≥ 6 need a new
uniform witness; that is a later cycle.

Kill: if the index bookkeeping behind P66 or P68 exceeds two sessions,
record the obstruction and ship what compiles.

## Outcome (recorded after the run)

* **P66 held:** `conj_glue`.
* **P67 held:** `canon_glue`, via `mem_range_M₀`, a coordinate description
  of low.
* **P68 held:** `glue_split`, by `τ_pairing`. Also `lie_glue` and
  `glue_obstruction`. Standard axioms only.
* The kill was not triggered; one session sufficed.
* Honest scope. Phase 44 already covers every very even class with parts
  in {2, 4}, so gluing adds no new class yet. Its value is as the
  assembly step once uniform witnesses for [2s, 2s] with s ≥ 3 exist.
* Failed compiles: simp rewriting `natAdd` into `addNat` before the
  finSumFinEquiv lemmas fired (fixed with `simp only`), unused simp
  arguments, a rewrite motive on a decidable `if` (fixed by
  parametrizing indices through τ.symm), and `eq_comm` orientation.
