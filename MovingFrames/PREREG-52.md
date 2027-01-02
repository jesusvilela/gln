# Pre-registration · phase 52: a nilpotent splits iff all its parts are even

Written 2027-01-01 at d2f348167, before the proof.

K is any field with 2 ≠ 0; no algebraic closure. N ∈ so(split n) is
nilpotent with a Jordan basis of shape len (one exists by §49).

* **P83:** an isometry preserving a Lagrangian has determinant 1.
* **P84:** if every len i is even then 2·dim L(N) = dim V. Since L(N) is
  preserved by the centralizer of N, every isometry commuting with N has
  determinant 1.
* **P85:** if some len i = d is odd, there is x with Nᵈx = 0 and
  B(x, Nᵈ⁻¹x) ≠ 0. With X = (x, Nx, …, Nᵈ⁻¹x) and g = XᵀGX, the matrix
  Y = 1 − 2Xg⁻¹XᵀG is an isometry commuting with N, and det Y = (−1)ᵈ.
* **P86:** N is not SO-conjugate to PNP iff every len i is even. This
  strengthens §51 to general fields and adds the converse.

Control, exhaustive on so(4) over F₅ (all 5⁶ skew matrices): for each
O-orbit of nilpotents, test by enumeration of O whether the centralizer has
an element of determinant −1. Predicted: it has none exactly for [2,2].

Not claimed: that even parts have even multiplicity in so(V). P86 does not
need it, but the phrase "very even" presupposes it.
Kill: any orbit where the centralizer test disagrees with parity.

## Outcome (recorded after the run)

* **P83 held:** `det_of_lagrangian`. **P84 held:** `canon_large`,
  `canon_stable`, `det_of_even`. **P85 held:** `exists_anisotropic`,
  `exists_det_neg`. **P86 held:** `splits_iff`. Standard axioms only.
* P85's route to x: if B(x, Nᵈ⁻¹x) vanished on ker Nᵈ, polarization would
  put the end of the odd chain in (ker Nᵈ)^⊥ = im Nᵈ, which its
  coordinates rule out.
* Control `centralizer_control.py`, exhaustive over 𝔽₅: |O| = 28800 and
  625 nilpotents. Centralizers have an element of determinant −1 for
  [3,1] (two O-orbits of 288) and [1,1,1,1], and none for [2,2] (48).
  Kill not triggered.
* Failed compiles: set-coercion mismatches in kernel membership, a
  deprecated `isOrtho_def`, a missing decidability instance, and a
  timeout removed by stating `isometry_mul` separately.
