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
