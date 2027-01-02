# Pre-registration · phase 39: the formal half of the canonical Lagrangian

Written 2027-01-01 at 14af94cac, before the proof, under the open goal.
Phase 38 measured that L(N) = ⨆ᵢ (im Nⁱ ⊓ ker Nⁱ) is Lagrangian. Two of the
three ingredients need no Jordan chains.

## Predictions (Lean; any commutative ring R, any module V)

* **P52, transport:** for a linear equivalence e : V ≃ W,
  L(e N e⁻¹) = e(L(N)).
* **P53, isotropy:** if B(N x, y) = −B(x, N y) for all x, y, then
  B(u, w) = 0 for all u, w ∈ L(N). Argument: for u ∈ im Nⁱ ∩ ker Nⁱ and
  w = Nʲ b ∈ ker Nʲ with i ≤ j, B(u, Nʲ b) = ±B(Nʲ u, b) = 0. The case
  j < i is symmetric.
* **P54, consequence:** for orthogonal X with X N X⁻¹ = N′,
  X L(N) = L(N′).

Not in scope: dim L(N) = n, which needs Jordan chains, and the family
criterion.

## Kill

P53 is a general claim. If the proof needs a hypothesis beyond
skewness, such as a field or 2 invertible, record it rather than
weakening the statement silently.

## Outcome (recorded after the run)

* **P52 held:** `canon_conj`, L(e N e⁻¹) = e(L(N)) for any linear
  equivalence over any commutative ring.
* **P53 held:** `canon_isotropic`. Skewness alone suffices: no field, no
  2⁻¹ and no nondegeneracy. The proof moves the larger power across
  (`skew_pow`, `piece_orth`) and inducts over the supremum.
* **P54:** immediate from P52 with e = X. No separate theorem was added.
* What remains of Phase 38's measured claim: dim L(N) = n for very even N,
  which needs Jordan chains, and the family criterion.
* Failed compiles: `conj_comp` pattern, the power commutation in
  `skew_pow`, the `iSup_induction` motive name (`motive`, not `C`), and a
  no-progress simp.
