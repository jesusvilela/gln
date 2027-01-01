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
