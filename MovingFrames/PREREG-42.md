# Pre-registration · phase 42: the canonical subspace of a direct sum

Written 2027-01-01 at 8e753dfc7, before the proof, under the open goal.

* **P58:** L(N₁ ⊕ N₂) = L(N₁) × L(N₂) for block-diagonal N₁ ⊕ N₂ over any
  commutative ring.
* **P59:** over a field, dim L(N₁ ⊕ N₂) = dim L(N₁) + dim L(N₂). So if each
  L(Nᵢ) is half of Vᵢ, then L of the sum is half of V₁ × V₂. With Phase 41
  this makes L Lagrangian for every orthogonal sum of uniform classes.
  That includes the programme's own mixed witnesses, e.g.
  [4,4,2,2] = [4,4] ⊕ [2,2].

Scope, stated plainly: this is for constructed direct sums. That every very
even nilpotent is conjugate to one is Jordan theory, not proved here. The
family criterion also remains open.

## Outcome (recorded after the run)

* **P58 held:** `canon_prod`, over any commutative ring, with helpers
  `prodMap_pow` and `iSup_prod`.
* **P59 held:** `finrank_canon_prod`. It compiled on the first attempt.
* Combined with Phase 41: for an orthogonal sum of uniform classes,
  dim L = n₁ + n₂ = half the dimension, and §39 gives isotropy for the sum
  form. Stated as arithmetic, not as a separate theorem.
* Scope unchanged: constructed direct sums only. The general mixed class
  and the family criterion remain measured.
