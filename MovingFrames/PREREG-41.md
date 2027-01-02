# Pre-registration · phase 41: L(N) is Lagrangian for uniform very even classes

Written 2027-01-01 at 739be19cb, before the proof, under the open goal.

* **P56:** finrank(im Nⁱ ⊓ ker Nⁱ) + rank N²ⁱ = rank Nⁱ over a field,
  with V finite-dimensional. Rank–nullity for Nⁱ restricted to im Nⁱ; no
  Jordan chains.
* **P57:** if B is nondegenerate, N is skew, N^(2s) = 0 and
  2 · rank Nˢ = dim V, then 2 · dim L(N) = dim V. This covers the classes
  [2s,…,2s], since for type [2s]^c, rank Nˢ = c·s.

Out of scope: mixed classes. There the pieces overlap and max over i
undercounts, so a chain-free count of the sum is needed and not attempted
here.

Kill: if P56 needs more than rank–nullity, record what.

## Outcome (recorded after the run)

* **P56 held:** `piece_dim`, by rank–nullity alone, following the Phase 08
  `increment` pattern.
* **P57 held:** `canon_lagrangian_uniform`. It compiled on the first
  attempt.
* So L(N) is proved Lagrangian for uniform classes [2s,…,2s]. The
  hypotheses N^(2s) = 0 and 2 rank Nˢ = dim V are checkable; for the
  Phase 35 and 36 witnesses they follow from Phase 37. Mixed classes
  remain measured (§38).
