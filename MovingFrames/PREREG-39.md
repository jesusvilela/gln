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
