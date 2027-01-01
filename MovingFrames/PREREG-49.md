# Pre-registration · phase 49: every nilpotent has a Jordan basis (P78)

Written 2027-01-01 at a5bb2d6d7, before the proof.

* **Statement.** For N : End K V with V finite-dimensional over a field
  and Nⁿ = 0, there are finitely many vectors vᵢ and lengths ℓᵢ such
  that {Nʲvᵢ : j ≤ ℓᵢ} is a basis and N^(ℓᵢ+1)vᵢ = 0. Consequently N has
  a Jordan basis in the sense of Phase 48.
* **Route.** Induct on k in the claim that every N-stable W with
  Nᵏ(W) = 0 has such chains. For the step, take chains (wᵢ, ℓᵢ) of N(W).
  Lift them to vᵢ ∈ W with Nvᵢ = wᵢ. Append a basis uₖ of a complement C
  of span{tails N^(ℓᵢ)wᵢ} inside W ∩ ker N, as chains of length 1.
  - Independence: apply N, then independence of the old family; then
    independence of tails ⊕ u.
  - Spanning: for x ∈ W, write Nx in the old span, lift, and the
    remainder lies in W ∩ ker N = span tails ⊔ C.
* Kill: if dependent Fin/Sigma bookkeeping exceeds two sessions. Fallback:
  state chains over a non-dependent index and record the gap.
