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

## Outcome (recorded after the run)

* **P78 held:** `chains_step`, `chains_of_pow` and `exists_jordan`. Every
  nilpotent N on a finite-dimensional space over a field has a Jordan
  basis in the Phase 48 sense. Standard axioms only; one session; the
  kill was not triggered.
* The route was as registered. Inducting on k in Nᵏ(W) = 0 avoided any
  strict-dimension case split. Spanning was proved directly (lift, with
  the remainder in W ∩ ker N), with no dimension count.
* Control: `jordan_control.py` over 𝔽₁₃₇, seed 137137. It runs the same
  construction on 60 random P J_λ P⁻¹; 60/60 gave a basis with chain
  lengths equal to λ. It shares the algorithm with the proof, so it is a
  construction check, not an independent witness.
* Failed compiles: a deprecated `Fin.coe_castSucc`, `congr 1` closing
  more goals than expected (twice), a motive error rewriting C inside
  `Fin (finrank K C)`, and the empty inner sum over `Fin (ℓ' (inr k))`.
* **Open, P79:** the kernel profile determines the multiset of chain
  lengths. With `conj_of_jordan`, this gives conjugacy from equal
  profiles, i.e. Finding 4 for nilpotents.
