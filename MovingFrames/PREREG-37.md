# Pre-registration · phase 37: the Jordan types of the constructions

Written 2027-01-01 at 1717dccf3, before any proof, under the open goal.
Phases 35–36 measured, but did not state in Lean, the Jordan types of
their witnesses. Here "Jordan type" means the kernel profile of Phase 08:
m ↦ dim ker Nᵐ equals `profile sizes m`.

## Predictions (Lean, over a field F)

* **P46:** rank N₁(b) = rank b for every n×n block b.
* **P47:** if det a ≠ 0, then dim ker N₁(a)ᵐ = profile (replicate n 2) m
  for all m.
* **P48:** for the Phase 36 witness in dimension 8k,
  dim ker Nᵐ = profile (replicate (2k) 4) m for all m. Route: N² = N₁(a)
  and N³ = N₁(A a) have ranks 4k and 2k, and N⁴ = 0. dim ker N = 2k then
  follows from the antitone layers of Phase 08 (`increment`), without
  computing rank N.

Control: `square_control.py` and `lagrangian_control.py` already measure
these types. They are not re-run for this cycle.

## Kill and fallback

If P48's concavity step does not go through, state the profile for m ≥ 2
only, and record the failure.

## Outcome (recorded after the run)

* **P46 held:** `rank_N₁`. It goes through `rank_corner`, which factors the
  corner block as E · b · C with Eᵀ E = 1 and C Cᵀ = 1.
* **P47 held:** `profile_N₁`, for det a ≠ 0 over any field.
* **P48 held:** `profile_four`, by the route pre-registered. The ranks of
  N² and N³ are 4k and 2k, and N⁴ = 0. dim ker N = 2k is forced by the
  Phase 08 increments together with `layer_succ_le`; rank N is never
  computed.
* So the Jordan types of the Phase 35–36 witnesses, previously measured,
  are now proved as kernel profiles over any field. This is the sense in
  which Phase 08 recovers the partition.
* Failed compiles: a wrong lemma namespace (`Module.End.mul_eq_comp`),
  `0 + 1` numerals that blocked omega, and one unused simp argument.
