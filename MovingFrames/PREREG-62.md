# Pre-registration · phase 62: alternating matrices, for Mathlib

Written 2027-01-01 at 492a22566, before the proof.

Call A alternating when Aᵀ = −A and its diagonal is zero.

* **P104:** over any commutative ring an alternating matrix of odd size
  has determinant 0.
* **P105:** over any field, characteristic 2 included, an alternating
  matrix has even rank. This extends `even_rank_of_skew` (§57).

The file imports only Mathlib, indexes by any finite type, and uses no
definition of this programme, so it can be offered upstream.

Control: all alternating matrices with n ≤ 5 over 𝔽₂ and n ≤ 4 over 𝔽₃;
determinants over ℤ/4 for n = 3. Negative: over 𝔽₂ the 1 × 1 identity
satisfies Aᵀ = −A and has rank 1, so the diagonal condition is needed.
Kill: an alternating matrix of odd rank.
