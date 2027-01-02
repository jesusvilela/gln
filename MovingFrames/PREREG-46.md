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

## Outcome (recorded after the run)

* **P69 held:** `S_pow_apply`, `S_pow_nil`.
* **P70 held:** `pow_Nu`, with the recursion `TU`, and `T_apply` giving
  the closed form [r + t + 1 = c + k ∧ r < k], so `T_top`: Tₛ = 1. The
  diagonal sub-blocks vanish through the `offm`/`dg` product rules.
* **P71 held:** `lie_pow`, `Qu_transpose`, `U_top`. The bottom-left block
  is (−1)ˢ, obtained by symmetry without computing it directly.
* **P72 held:** `canon_Nu` (L(N) = low) and `uniform_obstruction`.
  Standard axioms only. The kill was not triggered.
* Control: `uniform_control.py` over 𝔽₁₃₁, seed 131131. Types
  [2s, 2s] for s = 1…5; L(N) = low; family parity 40/40 at s = 3; a glue
  of s = 3 and s = 1 has type [6,6,2,2] with L = low. `mixed_control.py`
  got a `__main__` guard so it can be imported.
* Consequence, stated precisely. Every very even partition is a union of
  pairs [2s, 2s]. Iterating `glue` over the `Nu` witnesses yields, for
  each such partition, an N in so(split) with L(N) = low (by `canon_glue`
  at each step), and hence an SO-splitting (`not_SO_of_canon`). This is
  proved one glue at a time; no single Lean statement quantifies over
  partitions. The Jordan type of the glued witness is measured, not
  proved.
* Failed compiles: simp unfolding `S` inside `S ^ k` before the induction
  hypothesis applied, omega-shaped goals left by simp, the direction of
  `transpose_pow`, a missing `Matrix.smul_neg`, and `Fin` successor
  normalization.
