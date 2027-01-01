# Pre-registration · phase 46: uniform witnesses [2s, 2s] for every s

Written 2027-01-01 at 8471f51e5, before any Lean proof, under the open
goal. **Disclosure:** a probe over 𝔽₁₀₁ for s = 1…5 showed that the
construction below is in so(split) with type [2s, 2s], and that
Nˢ = N₁(Q) with Q = [[0, 1], [(−1)ˢ, 0]].

Construction (s = t + 1): S is the shift on Fin s, X = E₀,ₜ,
A = diag(S, −Sᵀ), B = [[0, X], [−Xᵀ, 0]], N = Nb A B on Fin(2s + 2s).

## Predictions (Lean, over a field)

* **P69:** (Sᵏ)ᵣ꜀ = [r = c + k], so Sˢ = 0.
* **P70:** Nᵏ = [[Aᵏ, Qₖ], [0, (−Aᵀ)ᵏ]], with Qₖ₊₁ = A Qₖ + B(−Aᵀ)ᵏ. The
  top-right sub-block Tₖ of Qₖ has entries [r + t + 1 = c + k ∧ r < k],
  so Tₛ = 1.
* **P71:** (Nᵏ)ᵀ G = (−1)ᵏ G Nᵏ, which forces the bottom-left sub-block of
  Qₛ to be (−1)ˢ. So Nˢ = N₁(Q) with Q invertible.
* **P72:** L(N) = low, and N is not SO-conjugate to PNP. Combined with
  §45, gluing gives every very even class for the glued representatives.
  Jordan types are measured by a control, not proved.

Kill: if P70's diagonal-sub-block bookkeeping exceeds two sessions, record
it and ship P69 with the recursion.
