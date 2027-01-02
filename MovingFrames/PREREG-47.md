# Pre-registration · phase 47: Jordan types of the glued witnesses, proved

Written 2027-01-01 at 225ea8661, before the proof, under the open goal.

* **P73:** if a sequence d : ℕ → ℕ is antitone, Σ_{i<s} dᵢ = 2s, and
  Σ_{s≤i<2s} dᵢ = 2s, then dᵢ = 2 for all i < 2s.
* **P74:** Nu (§46) has kernel profile [2s, 2s]. The inputs are
  dim ker Nˢ = 2s (rank N₁(Q) = rank Q = 2s), N²ˢ = 0, and the Phase 08
  increments with `layer_succ_le`.
* **P75:** dim ker (glue N₁ N₂)ᵐ = dim ker N₁ᵐ + dim ker N₂ᵐ, so profiles
  add under glue. With P74, every glued representative of §46 has the
  intended Jordan type, as a kernel profile.

Kill: if P73's averaging argument needs more than Finset sum bounds,
record it.

## Outcome (recorded after the run)

* **P73 held:** `all_two`, by `sum_eq_sum_iff_of_le` and the two extreme
  terms d(s−1) ≤ 2 ≤ d(s).
* **P74 held:** `profile_Nu`, via `telescope`, the Phase 08 increments
  summed.
* **P75 held:** `ker_glue_pow` and `profile_glue`: profiles add under glue.
* Consequence. For every very even partition λ, iterating `glue` over the
  §46 witnesses gives an explicit N in so(split) with the following, all
  proved, one glue at a time:
  - kernel profile λ;
  - L(N) = low;
  - N not SO-conjugate to PNP.
  The one remaining gap, classical and requiring Jordan theory: every
  nilpotent of the class is O-conjugate to this N.
* Failed compiles: `set` creating motive problems (removed), `ker 1` in
  the base case, and an ambiguous `conj_pow`.
